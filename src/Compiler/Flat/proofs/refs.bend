# flat: plain Naive + Flat function-reference invariants
# ======================================================
#
# Target-agnostic proof that every Nt.Fn referenced in plain-code blocks
# (Who.Blocks) is either a runtime function < 129, a local block of the same
# home with index < len(blocks), or entry 0 of a def matching SideSigOk.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Boo
import ../../Prims/proofs/kit.bend as Pk
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Levels/impl.bend as Lv
import ../../Levels/proofs/all.bend as La
import ../../Code/impl.bend as Cd0
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proofs/view.bend as Fv
import ../../Face/impl.bend as Fc
import ../../Drive/proofs/call_defs.bend as Cf
import ../../Build/program.bend as Bp
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./kit.bend as Fk
import ./names.bend as Na
import ./run_levels.bend as L
import ./whole_plain.bend as Who
import ./bytes_walk.bend as Bwk
import ./select_refs.bend as Sr

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def and.map(+a1: Bool, +b1: Bool, +a2: Bool, +b2: Bool, +h: {a1 && b1 == True{} : Bool},
  fa: {a1 == True{} : Bool} -> {a2 == True{} : Bool}, fb: {b1 == True{} : Bool} -> {b2 == True{} : Bool}) ->
  {a2 && b2 == True{} : Bool}:
  K.and.i(a2, b2, fa(K.and.l(a1, b1, h)), fb(K.and.r(a1, b1, h)))

def and.map.r(+a: Bool, +b1: Bool, +b2: Bool, +h: {a && b1 == True{} : Bool},
  fb: {b1 == True{} : Bool} -> {b2 == True{} : Bool}) ->
  {a && b2 == True{} : Bool}:
  K.and.i(a, b2, K.and.l(a, b1, h), fb(K.and.r(a, b1, h)))

def and3.map(+a1: Bool, +b1: Bool, +c1: Bool, +a2: Bool, +b2: Bool, +c2: Bool,
  +h: {(a1 && b1) && c1 == True{} : Bool},
  fa: {a1 == True{} : Bool} -> {a2 == True{} : Bool},
  fb: {b1 == True{} : Bool} -> {b2 == True{} : Bool},
  fc: {c1 == True{} : Bool} -> {c2 == True{} : Bool}) ->
  {(a2 && b2) && c2 == True{} : Bool}:
  and.map(a1 && b1, c1, a2 && b2, c2, h, h1 => and.map(a1, b1, a2, b2, h1, fa, fb), fc)

def and3.map.r(+a: Bool, +b1: Bool, +c1: Bool, +b2: Bool, +c2: Bool,
  +h: {(a && b1) && c1 == True{} : Bool},
  fb: {b1 == True{} : Bool} -> {b2 == True{} : Bool},
  fc: {c1 == True{} : Bool} -> {c2 == True{} : Bool}) ->
  {(a && b2) && c2 == True{} : Bool}:
  and.map(a && b1, c1, a && b2, c2, h, h1 => and.map.r(a, b1, b2, h1, fb), fc)

def and3.map.lr(+a1: Bool, +b: Bool, +c1: Bool, +a2: Bool, +c2: Bool,
  +h: {(a1 && b) && c1 == True{} : Bool},
  fa: {a1 == True{} : Bool} -> {a2 == True{} : Bool},
  fc: {c1 == True{} : Bool} -> {c2 == True{} : Bool}) ->
  {(a2 && b) && c2 == True{} : Bool}:
  and.map(a1 && b, c1, a2 && b, c2, h, +h1 => K.and.i(a2, b, fa(K.and.l(a1, b, h1)), K.and.r(a1, b, h1)), fc)

def Flat.bs(r: Fa.Flat) -> List<&2, Fl.Block>:
  match r:
    case Fa.Flat{_, bs, _}: bs

def Flat.u(r: Fa.Flat) -> Nat:
  match r:
    case Fa.Flat{_, _, u}: u

def lt.zero.absurd(-P: Type, n: Nat, h: {Nat.is_lt(n, 0n) == True{} : Bool}) -> P:
  match n h:
    case 0n hf: K.ff(P, hf)
    case 1n+_ hf: K.ff(P, hf)

def home.refl(h: Nt.Home) -> {Nt.Home.is_eq(h, h) == True{} : Bool}:
  Na.fn.refl(h, 0n)

def down.u_eq(bs: List<&2, Fl.Block>, +h: Nt.Home, +m: Nat, u: Nat, hd: Na.Down(bs, h, m, u)) -> {u == Nat.add(m, List.length(&2, Fl.Block, bs)) : Nat}:
  match bs u hd:
    case Nil{} +u0 e:
      Equal.trans(Nat, u0, m, Nat.add(m, 0n), Equal.sym(Nat, m, u0, e), Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)))
    case Con{+b, +rest} 0n f:
      K.ff({0n == Nat.add(m, 1n+List.length(&2, Fl.Block, rest)) : Nat}, f)
    case Con{_, +rest} 1n+(+v) Tuple{_, hr}:
      Equal.trans(Nat, 1n+v, 1n+Nat.add(m, List.length(&2, Fl.Block, rest)), Nat.add(m, 1n+List.length(&2, Fl.Block, rest)),
        Equal.cong(Nat, Nat, z => 1n+z, v, Nat.add(m, List.length(&2, Fl.Block, rest)), down.u_eq(rest, h, m, v, hr)),
        Equal.sym(Nat, Nat.add(m, 1n+List.length(&2, Fl.Block, rest)), 1n+Nat.add(m, List.length(&2, Fl.Block, rest)), K.add.succ(m, List.length(&2, Fl.Block, rest))))

def flat.u_eq.of(r: Fa.Flat, +h: Nt.Home, +m: Nat, hi: Na.Is(r, h, m)) -> {Flat.u(r) == Nat.add(m, List.length(&2, Fl.Block, Flat.bs(r))) : Nat}:
  match r hi:
    case Fa.Flat{_, +bs, +u} hd:
      down.u_eq(bs, h, m, u, hd)

def code.flat.u_eq(+c: Cd0.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +env: Fa.Env(), +n: Nat, +m: Nat) ->
  {Flat.u(Fa.Code.flat(c, Fa.Place{h, ns}, env, n, Nil{}, m)) == Nat.add(m, List.length(&2, Fl.Block, Flat.bs(Fa.Code.flat(c, Fa.Place{h, ns}, env, n, Nil{}, m)))) : Nat}:
  flat.u_eq.of(Fa.Code.flat(c, Fa.Place{h, ns}, env, n, Nil{}, m), h, m, Na.flat.is(c, h, ns, env, n, Nil{}, m, m, {==}))

# Part 6b.4: Plain Naive + Flat reference invariants (FnRefOk & Def.run no-pap)
# -----------------------------------------------------------------------------

def SideSigOk(s: Nt.Side, m: Maybe<&2, Nv.Sig>) -> Bool:
  match s:
    case Nt.Side.call{}:
      Maybe.is_some(&2, Nv.Sig, m)
    case Nt.Side.value{}:
      Pl.Sig.is_fun(m)
    case Nt.Side.tree{}:
      Pl.Sig.is_fun(m)

def FnRefOk(f: Nt.Fn, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat) -> Bool:
  match f:
    case Nt.Fn.rt{u}:
      Nat.is_lt(u, 129n)
    case Nt.Fn.def{+s, +k, +u}:
      Bool.or(
        Bool.and(Nt.Home.is_eq(Nt.Home.def{s, k}, own_h), Nat.is_lt(u, bound)),
        Bool.and(Nat.is_eq(u, 0n), SideSigOk(s, Nm.Trie.get(Nv.Sig, k, sg))))

def FlValRefOk(v: Fl.Val, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat) -> Bool:
  match v:
    case Fl.Val.fun{f, vs}:
      FnRefOk(f, sg, own_h, bound) && FlValRefOk(vs, sg, own_h, bound)
    case Fl.Val.exp{f, vs}:
      FnRefOk(f, sg, own_h, bound) && FlValRefOk(vs, sg, own_h, bound)
    case Fl.Val.tup{_, a, b}:
      FlValRefOk(a, sg, own_h, bound) && FlValRefOk(b, sg, own_h, bound)
    case Fl.Val.ctor{_, vs}:
      FlValRefOk(vs, sg, own_h, bound)
    case Fl.Val.con{a, b}:
      FlValRefOk(a, sg, own_h, bound) && FlValRefOk(b, sg, own_h, bound)
    case _:
      True{}

def FlAtomRefOk(a: Fl.Atom, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat) -> Bool:
  match a:
    case Fl.Atom.imm{v}:
      FlValRefOk(v, sg, own_h, bound)
    case Fl.Atom.loc{_}:
      True{}

def FlAtomsRefOk(as: List<&2, Fl.Atom>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      FlAtomRefOk(a, sg, own_h, bound) && FlAtomsRefOk(rest, sg, own_h, bound)

def FlOpRefOk(o: Fl.Op, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      FlAtomRefOk(a, sg, own_h, bound) && FlAtomRefOk(b, sg, own_h, bound)
    case Fl.Op.con{a, b}:
      FlAtomRefOk(a, sg, own_h, bound) && FlAtomRefOk(b, sg, own_h, bound)
    case Fl.Op.ctor{_, as}:
      FlAtomsRefOk(as, sg, own_h, bound)
    case Fl.Op.fun{f, as}:
      FnRefOk(f, sg, own_h, bound) && FlAtomsRefOk(as, sg, own_h, bound)
    case Fl.Op.exp{f, as}:
      FnRefOk(f, sg, own_h, bound) && FlAtomsRefOk(as, sg, own_h, bound)
    case Fl.Op.prim{_, _, _}:
      False{}
    case Fl.Op.pick{_, _, _, _, _}:
      False{}
    case Fl.Op.whole{_}:
      False{}

def FlCodeRefOk(c: Fl.Code, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat) -> Bool:
  match c:
    case Fl.Code.op{o, d}:
      FlOpRefOk(o, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound)
    case Fl.Code.push{f, as, d}:
      FnRefOk(f, sg, own_h, bound) && FlAtomsRefOk(as, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound)
    case Fl.Code.open{a, d}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound)
    case Fl.Code.more{a, h, m}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound) && FlCodeRefOk(m, sg, own_h, bound)
    case Fl.Code.split{_, a, d}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound)
    case Fl.Code.unpair{a, d}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound)
    case Fl.Code.pair{_, a, d}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound)
    case Fl.Code.data{a, d}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound)
    case Fl.Code.rfl{a, d}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound)
    case Fl.Code.mat{a, _, h, m}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound) && FlCodeRefOk(m, sg, own_h, bound)
    case Fl.Code.norm{a, d}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound)
    case Fl.Code.arm{a, _, _, h, o, m}:
      FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound) && FlCodeRefOk(o, sg, own_h, bound) && FlCodeRefOk(m, sg, own_h, bound)
    case Fl.Code.num{_, _, _, _}:
      False{}
    case Fl.Code.test{_, _, _, _, _}:
      False{}
    case Fl.Code.len{_, _, _}:
      False{}
    case Fl.Code.at{_, _, _, _, _}:
      False{}
    case Fl.Code.put{_, _, _, _, _, _}:
      False{}
    case Fl.Code.ret{a}:
      FlAtomRefOk(a, sg, own_h, bound)
    case Fl.Code.eval{a}:
      FlAtomRefOk(a, sg, own_h, bound)
    case Fl.Code.app{_, f, x}:
      FlAtomRefOk(f, sg, own_h, bound) && FlAtomRefOk(x, sg, own_h, bound)
    case Fl.Code.apply{_, f, p}:
      FlAtomRefOk(f, sg, own_h, bound) && FlAtomRefOk(p, sg, own_h, bound)
    case Fl.Code.jump{f, as}:
      FnRefOk(f, sg, own_h, bound) && FlAtomsRefOk(as, sg, own_h, bound)
    case Fl.Code.min{a, b}:
      FlAtomRefOk(a, sg, own_h, bound) && FlAtomRefOk(b, sg, own_h, bound)
    case Fl.Code.stuck{}:
      True{}

def FlBlocksRefOk(bs: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      FlCodeRefOk(c, sg, own_h, bound) && FlBlocksRefOk(rest, sg, own_h, bound)

def fn.ref_ok.mono(f: Nt.Fn, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  hle: Le(b1, b2), h: {FnRefOk(f, sg, own_h, b1) == True{} : Bool}) ->
  {FnRefOk(f, sg, own_h, b2) == True{} : Bool}:
  match f h:
    case Nt.Fn.rt{_} h0:
      h0
    case Nt.Fn.def{+s, +k, +u} h0:
      Boo.or.map(Bool.and(Nt.Home.is_eq(Nt.Home.def{s, k}, own_h), Nat.is_lt(u, b1)),
        Bool.and(Nat.is_eq(u, 0n), SideSigOk(s, Nm.Trie.get(Nv.Sig, k, sg))),
        Bool.and(Nt.Home.is_eq(Nt.Home.def{s, k}, own_h), Nat.is_lt(u, b2)),
        Bool.and(Nat.is_eq(u, 0n), SideSigOk(s, Nm.Trie.get(Nv.Sig, k, sg))), h0,
        +hl => K.and.i(Nt.Home.is_eq(Nt.Home.def{s, k}, own_h), Nat.is_lt(u, b2),
          K.and.l(Nt.Home.is_eq(Nt.Home.def{s, k}, own_h), Nat.is_lt(u, b1), hl),
          K.lt.le.lt(u, b1, b2, K.and.r(Nt.Home.is_eq(Nt.Home.def{s, k}, own_h), Nat.is_lt(u, b1), hl), hle)),
        hr => hr)

def fl.val.ref_ok.mono(v: Fl.Val, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  +hle: Le(b1, b2), h: {FlValRefOk(v, sg, own_h, b1) == True{} : Bool}) ->
  {FlValRefOk(v, sg, own_h, b2) == True{} : Bool}:
  match v h:
    case Fl.Val.fun{+f, +vs} +h0:
      K.and.i(FnRefOk(f, sg, own_h, b2), FlValRefOk(vs, sg, own_h, b2),
        fn.ref_ok.mono(f, sg, own_h, b1, b2, hle, K.and.l(FnRefOk(f, sg, own_h, b1), FlValRefOk(vs, sg, own_h, b1), h0)),
        fl.val.ref_ok.mono(vs, sg, own_h, b1, b2, hle, K.and.r(FnRefOk(f, sg, own_h, b1), FlValRefOk(vs, sg, own_h, b1), h0)))
    case Fl.Val.exp{+f, +vs} +h0:
      K.and.i(FnRefOk(f, sg, own_h, b2), FlValRefOk(vs, sg, own_h, b2),
        fn.ref_ok.mono(f, sg, own_h, b1, b2, hle, K.and.l(FnRefOk(f, sg, own_h, b1), FlValRefOk(vs, sg, own_h, b1), h0)),
        fl.val.ref_ok.mono(vs, sg, own_h, b1, b2, hle, K.and.r(FnRefOk(f, sg, own_h, b1), FlValRefOk(vs, sg, own_h, b1), h0)))
    case Fl.Val.tup{_, +a, +b} +h0:
      K.and.i(FlValRefOk(a, sg, own_h, b2), FlValRefOk(b, sg, own_h, b2),
        fl.val.ref_ok.mono(a, sg, own_h, b1, b2, hle, K.and.l(FlValRefOk(a, sg, own_h, b1), FlValRefOk(b, sg, own_h, b1), h0)),
        fl.val.ref_ok.mono(b, sg, own_h, b1, b2, hle, K.and.r(FlValRefOk(a, sg, own_h, b1), FlValRefOk(b, sg, own_h, b1), h0)))
    case Fl.Val.ctor{_, +vs} h0:
      fl.val.ref_ok.mono(vs, sg, own_h, b1, b2, hle, h0)
    case Fl.Val.con{+a, +b} +h0:
      K.and.i(FlValRefOk(a, sg, own_h, b2), FlValRefOk(b, sg, own_h, b2),
        fl.val.ref_ok.mono(a, sg, own_h, b1, b2, hle, K.and.l(FlValRefOk(a, sg, own_h, b1), FlValRefOk(b, sg, own_h, b1), h0)),
        fl.val.ref_ok.mono(b, sg, own_h, b1, b2, hle, K.and.r(FlValRefOk(a, sg, own_h, b1), FlValRefOk(b, sg, own_h, b1), h0)))
    case Fl.Val.lab{_} _:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.nil{} _:
      {==}
    case Fl.Val.odd{_} _:
      {==}
    case Fl.Val.nat{_} _:
      {==}
    case Fl.Val.u32{_} _:
      {==}
    case Fl.Val.word{_, _} _:
      {==}

def fl.atom.ref_ok.mono(a: Fl.Atom, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  hle: Le(b1, b2), h: {FlAtomRefOk(a, sg, own_h, b1) == True{} : Bool}) ->
  {FlAtomRefOk(a, sg, own_h, b2) == True{} : Bool}:
  match a h:
    case Fl.Atom.loc{_} _:
      {==}
    case Fl.Atom.imm{+v} hv:
      fl.val.ref_ok.mono(v, sg, own_h, b1, b2, hle, hv)

def fl.atoms.ref_ok.mono(as: List<&2, Fl.Atom>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  +hle: Le(b1, b2), h: {FlAtomsRefOk(as, sg, own_h, b1) == True{} : Bool}) ->
  {FlAtomsRefOk(as, sg, own_h, b2) == True{} : Bool}:
  match as h:
    case Nil{} _:
      {==}
    case Con{+a, +rest} +h0:
      K.and.i(FlAtomRefOk(a, sg, own_h, b2), FlAtomsRefOk(rest, sg, own_h, b2),
        fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, K.and.l(FlAtomRefOk(a, sg, own_h, b1), FlAtomsRefOk(rest, sg, own_h, b1), h0)),
        fl.atoms.ref_ok.mono(rest, sg, own_h, b1, b2, hle, K.and.r(FlAtomRefOk(a, sg, own_h, b1), FlAtomsRefOk(rest, sg, own_h, b1), h0)))

def fl.op.ref_ok.mono(o: Fl.Op, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  +hle: Le(b1, b2), h: {FlOpRefOk(o, sg, own_h, b1) == True{} : Bool}) ->
  {FlOpRefOk(o, sg, own_h, b2) == True{} : Bool}:
  match o h:
    case Fl.Op.tup{_, +a, +b} +h0:
      K.and.i(FlAtomRefOk(a, sg, own_h, b2), FlAtomRefOk(b, sg, own_h, b2),
        fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, K.and.l(FlAtomRefOk(a, sg, own_h, b1), FlAtomRefOk(b, sg, own_h, b1), h0)),
        fl.atom.ref_ok.mono(b, sg, own_h, b1, b2, hle, K.and.r(FlAtomRefOk(a, sg, own_h, b1), FlAtomRefOk(b, sg, own_h, b1), h0)))
    case Fl.Op.con{+a, +b} +h0:
      K.and.i(FlAtomRefOk(a, sg, own_h, b2), FlAtomRefOk(b, sg, own_h, b2),
        fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, K.and.l(FlAtomRefOk(a, sg, own_h, b1), FlAtomRefOk(b, sg, own_h, b1), h0)),
        fl.atom.ref_ok.mono(b, sg, own_h, b1, b2, hle, K.and.r(FlAtomRefOk(a, sg, own_h, b1), FlAtomRefOk(b, sg, own_h, b1), h0)))
    case Fl.Op.ctor{_, +as} h0:
      fl.atoms.ref_ok.mono(as, sg, own_h, b1, b2, hle, h0)
    case Fl.Op.fun{+f, +as} +h0:
      K.and.i(FnRefOk(f, sg, own_h, b2), FlAtomsRefOk(as, sg, own_h, b2),
        fn.ref_ok.mono(f, sg, own_h, b1, b2, hle, K.and.l(FnRefOk(f, sg, own_h, b1), FlAtomsRefOk(as, sg, own_h, b1), h0)),
        fl.atoms.ref_ok.mono(as, sg, own_h, b1, b2, hle, K.and.r(FnRefOk(f, sg, own_h, b1), FlAtomsRefOk(as, sg, own_h, b1), h0)))
    case Fl.Op.exp{+f, +as} +h0:
      K.and.i(FnRefOk(f, sg, own_h, b2), FlAtomsRefOk(as, sg, own_h, b2),
        fn.ref_ok.mono(f, sg, own_h, b1, b2, hle, K.and.l(FnRefOk(f, sg, own_h, b1), FlAtomsRefOk(as, sg, own_h, b1), h0)),
        fl.atoms.ref_ok.mono(as, sg, own_h, b1, b2, hle, K.and.r(FnRefOk(f, sg, own_h, b1), FlAtomsRefOk(as, sg, own_h, b1), h0)))
    case Fl.Op.prim{_, _, _} hf:
      hf
    case Fl.Op.pick{_, _, _, _, _} hf:
      hf
    case Fl.Op.whole{_} hf:
      hf

def fl.code.ref_ok.mono(c: Fl.Code, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  +hle: Le(b1, b2), h: {FlCodeRefOk(c, sg, own_h, b1) == True{} : Bool}) ->
  {FlCodeRefOk(c, sg, own_h, b2) == True{} : Bool}:
  match c h:
    case Fl.Code.op{+o, +d} h0:
      and.map(FlOpRefOk(o, sg, own_h, b1), FlCodeRefOk(d, sg, own_h, b1), FlOpRefOk(o, sg, own_h, b2), FlCodeRefOk(d, sg, own_h, b2), h0,
        h1 => fl.op.ref_ok.mono(o, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(d, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.push{+f, +as, +d} h0:
      and3.map(FnRefOk(f, sg, own_h, b1), FlAtomsRefOk(as, sg, own_h, b1), FlCodeRefOk(d, sg, own_h, b1),
        FnRefOk(f, sg, own_h, b2), FlAtomsRefOk(as, sg, own_h, b2), FlCodeRefOk(d, sg, own_h, b2), h0,
        h1 => fn.ref_ok.mono(f, sg, own_h, b1, b2, hle, h1), h2 => fl.atoms.ref_ok.mono(as, sg, own_h, b1, b2, hle, h2), h3 => fl.code.ref_ok.mono(d, sg, own_h, b1, b2, hle, h3))
    case Fl.Code.open{+a, +d} h0:
      and.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(d, sg, own_h, b1), FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(d, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(d, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.more{+a, +ch, +cm} h0:
      and3.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(ch, sg, own_h, b1), FlCodeRefOk(cm, sg, own_h, b1),
        FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(ch, sg, own_h, b2), FlCodeRefOk(cm, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(ch, sg, own_h, b1, b2, hle, h2), h3 => fl.code.ref_ok.mono(cm, sg, own_h, b1, b2, hle, h3))
    case Fl.Code.split{_, +a, +d} h0:
      and.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(d, sg, own_h, b1), FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(d, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(d, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.unpair{+a, +d} h0:
      and.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(d, sg, own_h, b1), FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(d, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(d, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.pair{_, +a, +d} h0:
      and.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(d, sg, own_h, b1), FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(d, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(d, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.data{+a, +d} h0:
      and.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(d, sg, own_h, b1), FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(d, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(d, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.rfl{+a, +d} h0:
      and.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(d, sg, own_h, b1), FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(d, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(d, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.mat{+a, _, +ch, +cm} h0:
      and3.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(ch, sg, own_h, b1), FlCodeRefOk(cm, sg, own_h, b1),
        FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(ch, sg, own_h, b2), FlCodeRefOk(cm, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(ch, sg, own_h, b1, b2, hle, h2), h3 => fl.code.ref_ok.mono(cm, sg, own_h, b1, b2, hle, h3))
    case Fl.Code.norm{+a, +d} h0:
      and.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(d, sg, own_h, b1), FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(d, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(d, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.arm{+a, _, _, +ch, +co, +cm} h0:
      and.map(FlAtomRefOk(a, sg, own_h, b1) && FlCodeRefOk(ch, sg, own_h, b1) && FlCodeRefOk(co, sg, own_h, b1), FlCodeRefOk(cm, sg, own_h, b1),
        FlAtomRefOk(a, sg, own_h, b2) && FlCodeRefOk(ch, sg, own_h, b2) && FlCodeRefOk(co, sg, own_h, b2), FlCodeRefOk(cm, sg, own_h, b2), h0,
        h123 => and3.map(FlAtomRefOk(a, sg, own_h, b1), FlCodeRefOk(ch, sg, own_h, b1), FlCodeRefOk(co, sg, own_h, b1),
          FlAtomRefOk(a, sg, own_h, b2), FlCodeRefOk(ch, sg, own_h, b2), FlCodeRefOk(co, sg, own_h, b2), h123,
          h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.code.ref_ok.mono(ch, sg, own_h, b1, b2, hle, h2), h3 => fl.code.ref_ok.mono(co, sg, own_h, b1, b2, hle, h3)),
        h4 => fl.code.ref_ok.mono(cm, sg, own_h, b1, b2, hle, h4))
    case Fl.Code.num{_, _, _, _} hf: hf
    case Fl.Code.test{_, _, _, _, _} hf: hf
    case Fl.Code.len{_, _, _} hf: hf
    case Fl.Code.at{_, _, _, _, _} hf: hf
    case Fl.Code.put{_, _, _, _, _, _} hf: hf
    case Fl.Code.ret{+a} h0: fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h0)
    case Fl.Code.eval{+a} h0: fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h0)
    case Fl.Code.app{_, +f, +x} h0:
      and.map(FlAtomRefOk(f, sg, own_h, b1), FlAtomRefOk(x, sg, own_h, b1), FlAtomRefOk(f, sg, own_h, b2), FlAtomRefOk(x, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(f, sg, own_h, b1, b2, hle, h1), h2 => fl.atom.ref_ok.mono(x, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.apply{_, +f, +p} h0:
      and.map(FlAtomRefOk(f, sg, own_h, b1), FlAtomRefOk(p, sg, own_h, b1), FlAtomRefOk(f, sg, own_h, b2), FlAtomRefOk(p, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(f, sg, own_h, b1, b2, hle, h1), h2 => fl.atom.ref_ok.mono(p, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.jump{+f, +as} h0:
      and.map(FnRefOk(f, sg, own_h, b1), FlAtomsRefOk(as, sg, own_h, b1), FnRefOk(f, sg, own_h, b2), FlAtomsRefOk(as, sg, own_h, b2), h0,
        h1 => fn.ref_ok.mono(f, sg, own_h, b1, b2, hle, h1), h2 => fl.atoms.ref_ok.mono(as, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.min{+a, +b} h0:
      and.map(FlAtomRefOk(a, sg, own_h, b1), FlAtomRefOk(b, sg, own_h, b1), FlAtomRefOk(a, sg, own_h, b2), FlAtomRefOk(b, sg, own_h, b2), h0,
        h1 => fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, h1), h2 => fl.atom.ref_ok.mono(b, sg, own_h, b1, b2, hle, h2))
    case Fl.Code.stuck{} _: {==}

def fl.blocks.ref_ok.mono(bs: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  +hle: Le(b1, b2), h: {FlBlocksRefOk(bs, sg, own_h, b1) == True{} : Bool}) ->
  {FlBlocksRefOk(bs, sg, own_h, b2) == True{} : Bool}:
  match bs h:
    case Nil{} _:
      {==}
    case Con{Fl.Block{_, _, _, +c}, +rest} +h0:
      K.and.i(FlCodeRefOk(c, sg, own_h, b2), FlBlocksRefOk(rest, sg, own_h, b2),
        fl.code.ref_ok.mono(c, sg, own_h, b1, b2, hle, K.and.l(FlCodeRefOk(c, sg, own_h, b1), FlBlocksRefOk(rest, sg, own_h, b1), h0)),
        fl.blocks.ref_ok.mono(rest, sg, own_h, b1, b2, hle, K.and.r(FlCodeRefOk(c, sg, own_h, b1), FlBlocksRefOk(rest, sg, own_h, b1), h0)))

def fl.blocks.ref_ok.rev(bs: List<&2, Fl.Block>, +acc: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  hb: {FlBlocksRefOk(bs, sg, own_h, b) == True{} : Bool},
  ha: {FlBlocksRefOk(acc, sg, own_h, b) == True{} : Bool}) ->
  {FlBlocksRefOk(Fa.Blocks.rev(bs, acc), sg, own_h, b) == True{} : Bool}:
  match bs hb:
    case Nil{} _:
      ha
    case Con{Fl.Block{+f, +w, +n, +c}, +rest} +h0:
      fl.blocks.ref_ok.rev(rest, Con{Fl.Block{f, w, n, c}, acc}, sg, own_h, b,
        K.and.r(FlCodeRefOk(c, sg, own_h, b), FlBlocksRefOk(rest, sg, own_h, b), h0),
        K.and.i(FlCodeRefOk(c, sg, own_h, b), FlBlocksRefOk(acc, sg, own_h, b),
          K.and.l(FlCodeRefOk(c, sg, own_h, b), FlBlocksRefOk(rest, sg, own_h, b), h0), ha))

def fl.blocks.ref_ok.app(xs: List<&2, Fl.Block>, +ys: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  hx: {FlBlocksRefOk(xs, sg, own_h, b) == True{} : Bool},
  hy: {FlBlocksRefOk(ys, sg, own_h, b) == True{} : Bool}) ->
  {FlBlocksRefOk(List.append(&2, Fl.Block, xs, ys), sg, own_h, b) == True{} : Bool}:
  match xs hx:
    case Nil{} _:
      hy
    case Con{Fl.Block{_, _, _, +c}, +rest} +h0:
      K.and.i(FlCodeRefOk(c, sg, own_h, b), FlBlocksRefOk(List.append(&2, Fl.Block, rest, ys), sg, own_h, b),
        K.and.l(FlCodeRefOk(c, sg, own_h, b), FlBlocksRefOk(rest, sg, own_h, b), h0),
        fl.blocks.ref_ok.app(rest, ys, sg, own_h, b, K.and.r(FlCodeRefOk(c, sg, own_h, b), FlBlocksRefOk(rest, sg, own_h, b), h0), hy))

# Naive code reference invariant (Cd0RefOk)
# -----------------------------------------

def PapOk(pap_ok: Maybe<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Bool:
  match pap_ok:
    case Some{j}:
      Sd.Name.is_eq(k, j)
    case None{}:
      False{}

def Cd0AtomRefOk(a: Cd0.Atom, +sg: Nm.Trie<Nv.Sig>) -> Bool:
  match a:
    case Cd0.Atom.glo{k}:
      Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))
    case _:
      True{}

def Cd0AtomsRefOk(as: List<&2, Cd0.Atom>, +sg: Nm.Trie<Nv.Sig>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Cd0AtomRefOk(a, sg) && Cd0AtomsRefOk(rest, sg)

def Cd0RefOk(c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>) -> Bool:
  match c:
    case Cd0.Code.ret{a}:
      Cd0AtomRefOk(a, sg)
    case Cd0.Code.lit{_}:
      True{}
    case Cd0.Code.eval{a}:
      Cd0AtomRefOk(a, sg)
    case Cd0.Code.app{_, f, x}:
      Cd0AtomRefOk(f, sg) && Cd0AtomRefOk(x, sg)
    case Cd0.Code.apply{_, f, p}:
      Cd0AtomRefOk(f, sg) && Cd0AtomRefOk(p, sg)
    case Cd0.Code.call{k, as}:
      Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) && Cd0AtomsRefOk(as, sg)
    case Cd0.Code.jump{k}:
      Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, sg))
    case Cd0.Code.push{f, as, d}:
      Cd0RefOk(f, sg, pap) && Cd0AtomsRefOk(as, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.tup{_, a, b, d}:
      Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.con{a, b, d}:
      Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.clo{_, f, as, d}:
      Cd0RefOk(f, sg, pap) && Cd0AtomsRefOk(as, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.exp{f, as, d}:
      Cd0RefOk(f, sg, pap) && Cd0AtomsRefOk(as, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.pap{k, _, a, d}:
      PapOk(pap, k) && Cd0AtomRefOk(a, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.more{a, h, m}:
      Cd0AtomRefOk(a, sg) && Cd0RefOk(h, sg, pap) && Cd0RefOk(m, sg, pap)
    case Cd0.Code.open{a, d}:
      Cd0AtomRefOk(a, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.split{_, a, d}:
      Cd0AtomRefOk(a, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.unpair{a, d}:
      Cd0AtomRefOk(a, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.data{a, d}:
      Cd0AtomRefOk(a, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.mat{a, _, h, m}:
      Cd0AtomRefOk(a, sg) && Cd0RefOk(h, sg, pap) && Cd0RefOk(m, sg, pap)
    case Cd0.Code.case{a, _, _, h, m}:
      Cd0AtomRefOk(a, sg) && Cd0RefOk(h, sg, pap) && Cd0RefOk(m, sg, pap)
    case Cd0.Code.rfl{a, d}:
      Cd0AtomRefOk(a, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.min{a, b}:
      Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg)
    case Cd0.Code.cut{as, d}:
      Cd0AtomsRefOk(as, sg) && Cd0RefOk(d, sg, pap)
    case Cd0.Code.stuck{}:
      True{}

def cd0.ref_ok.whole(c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  h: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Cd0.Code.whole(c), sg, pap) == True{} : Bool}:
  match c h:
    case Cd0.Code.ret{_} h0: h0
    case Cd0.Code.lit{_} _: {==}
    case Cd0.Code.eval{_} h0: h0
    case Cd0.Code.app{_, _, _} h0: h0
    case Cd0.Code.apply{_, _, _} h0: h0
    case Cd0.Code.call{_, _} h0: h0
    case Cd0.Code.jump{_} h0: h0
    case Cd0.Code.push{+f, +as, +d} h0:
      and3.map.lr(Cd0RefOk(f, sg, pap), Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(f), sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0,
        h1 => cd0.ref_ok.whole(f, sg, pap, h1), h2 => cd0.ref_ok.whole(d, sg, pap, h2))
    case Cd0.Code.tup{_, +a, +b, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0, h1 => cd0.ref_ok.whole(d, sg, pap, h1))
    case Cd0.Code.con{+a, +b, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0, h1 => cd0.ref_ok.whole(d, sg, pap, h1))
    case Cd0.Code.clo{_, +f, +as, +d} h0:
      and3.map.lr(Cd0RefOk(f, sg, pap), Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(f), sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0,
        h1 => cd0.ref_ok.whole(f, sg, pap, h1), h2 => cd0.ref_ok.whole(d, sg, pap, h2))
    case Cd0.Code.exp{+f, +as, +d} h0:
      and3.map.lr(Cd0RefOk(f, sg, pap), Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(f), sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0,
        h1 => cd0.ref_ok.whole(f, sg, pap, h1), h2 => cd0.ref_ok.whole(d, sg, pap, h2))
    case Cd0.Code.pap{+k, _, +a, +d} h0:
      and.map.r(PapOk(pap, k) && Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0, h1 => cd0.ref_ok.whole(d, sg, pap, h1))
    case Cd0.Code.more{+a, +ch, +cm} h0:
      and3.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), Cd0RefOk(Cd0.Code.whole(ch), sg, pap), Cd0RefOk(Cd0.Code.whole(cm), sg, pap), h0,
        h1 => cd0.ref_ok.whole(ch, sg, pap, h1), h2 => cd0.ref_ok.whole(cm, sg, pap, h2))
    case Cd0.Code.open{+a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0, h1 => cd0.ref_ok.whole(d, sg, pap, h1))
    case Cd0.Code.split{_, +a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0, h1 => cd0.ref_ok.whole(d, sg, pap, h1))
    case Cd0.Code.unpair{+a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0, h1 => cd0.ref_ok.whole(d, sg, pap, h1))
    case Cd0.Code.data{+a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0, h1 => cd0.ref_ok.whole(d, sg, pap, h1))
    case Cd0.Code.mat{+a, _, +ch, +cm} h0:
      and3.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), Cd0RefOk(Cd0.Code.whole(ch), sg, pap), Cd0RefOk(Cd0.Code.whole(cm), sg, pap), h0,
        h1 => cd0.ref_ok.whole(ch, sg, pap, h1), h2 => cd0.ref_ok.whole(cm, sg, pap, h2))
    case Cd0.Code.case{+a, _, _, +ch, +cm} h0:
      and3.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), Cd0RefOk(Cd0.Code.whole(ch), sg, pap), Cd0RefOk(Cd0.Code.whole(cm), sg, pap), h0,
        h1 => cd0.ref_ok.whole(ch, sg, pap, h1), h2 => cd0.ref_ok.whole(cm, sg, pap, h2))
    case Cd0.Code.rfl{+a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0, h1 => cd0.ref_ok.whole(d, sg, pap, h1))
    case Cd0.Code.min{_, _} h0: h0
    case Cd0.Code.cut{+as, +d} h0:
      and.map.r(Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), Cd0RefOk(Cd0.Code.whole(d), sg, pap), h0, h1 => cd0.ref_ok.whole(d, sg, pap, h1))
    case Cd0.Code.stuck{} _: {==}

def cd0.ref_ok.with(fd: Bool, +c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  h: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Who.Code.with(fd, c), sg, pap) == True{} : Bool}:
  match fd:
    case True{}: cd0.ref_ok.whole(c, sg, pap, h)
    case False{}: h

def cd0.ref_ok.weaken(c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  h: {Cd0RefOk(c, sg, None{}) == True{} : Bool}) ->
  {Cd0RefOk(c, sg, pap) == True{} : Bool}:
  match c h:
    case Cd0.Code.ret{_} h0: h0
    case Cd0.Code.lit{_} _: {==}
    case Cd0.Code.eval{_} h0: h0
    case Cd0.Code.app{_, _, _} h0: h0
    case Cd0.Code.apply{_, _, _} h0: h0
    case Cd0.Code.call{_, _} h0: h0
    case Cd0.Code.jump{_} h0: h0
    case Cd0.Code.push{+f, +as, +d} h0:
      and3.map.lr(Cd0RefOk(f, sg, None{}), Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(f, sg, pap), Cd0RefOk(d, sg, pap), h0,
        h1 => cd0.ref_ok.weaken(f, sg, pap, h1), h2 => cd0.ref_ok.weaken(d, sg, pap, h2))
    case Cd0.Code.tup{_, +a, +b, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(d, sg, pap), h0, h1 => cd0.ref_ok.weaken(d, sg, pap, h1))
    case Cd0.Code.con{+a, +b, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(d, sg, pap), h0, h1 => cd0.ref_ok.weaken(d, sg, pap, h1))
    case Cd0.Code.clo{_, +f, +as, +d} h0:
      and3.map.lr(Cd0RefOk(f, sg, None{}), Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(f, sg, pap), Cd0RefOk(d, sg, pap), h0,
        h1 => cd0.ref_ok.weaken(f, sg, pap, h1), h2 => cd0.ref_ok.weaken(d, sg, pap, h2))
    case Cd0.Code.exp{+f, +as, +d} h0:
      and3.map.lr(Cd0RefOk(f, sg, None{}), Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(f, sg, pap), Cd0RefOk(d, sg, pap), h0,
        h1 => cd0.ref_ok.weaken(f, sg, pap, h1), h2 => cd0.ref_ok.weaken(d, sg, pap, h2))
    case Cd0.Code.pap{+k, +d0, +a, +d} hf:
      K.ff({Cd0RefOk(Cd0.Code.pap{k, d0, a, d}, sg, pap) == True{} : Bool}, hf)
    case Cd0.Code.more{+a, +ch, +cm} h0:
      and3.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, None{}), Cd0RefOk(cm, sg, None{}), Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), h0,
        h1 => cd0.ref_ok.weaken(ch, sg, pap, h1), h2 => cd0.ref_ok.weaken(cm, sg, pap, h2))
    case Cd0.Code.open{+a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(d, sg, pap), h0, h1 => cd0.ref_ok.weaken(d, sg, pap, h1))
    case Cd0.Code.split{_, +a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(d, sg, pap), h0, h1 => cd0.ref_ok.weaken(d, sg, pap, h1))
    case Cd0.Code.unpair{+a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(d, sg, pap), h0, h1 => cd0.ref_ok.weaken(d, sg, pap, h1))
    case Cd0.Code.data{+a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(d, sg, pap), h0, h1 => cd0.ref_ok.weaken(d, sg, pap, h1))
    case Cd0.Code.mat{+a, _, +ch, +cm} h0:
      and3.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, None{}), Cd0RefOk(cm, sg, None{}), Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), h0,
        h1 => cd0.ref_ok.weaken(ch, sg, pap, h1), h2 => cd0.ref_ok.weaken(cm, sg, pap, h2))
    case Cd0.Code.case{+a, _, _, +ch, +cm} h0:
      and3.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, None{}), Cd0RefOk(cm, sg, None{}), Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), h0,
        h1 => cd0.ref_ok.weaken(ch, sg, pap, h1), h2 => cd0.ref_ok.weaken(cm, sg, pap, h2))
    case Cd0.Code.rfl{+a, +d} h0:
      and.map.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(d, sg, pap), h0, h1 => cd0.ref_ok.weaken(d, sg, pap, h1))
    case Cd0.Code.min{_, _} h0: h0
    case Cd0.Code.cut{+as, +d} h0:
      and.map.r(Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, None{}), Cd0RefOk(d, sg, pap), h0, h1 => cd0.ref_ok.weaken(d, sg, pap, h1))
    case Cd0.Code.stuck{} _: {==}

def OpRefOk(o: Nv.Op, +sg: Nm.Trie<Nv.Sig>) -> Bool:
  match o:
    case Nv.Op.open{a}:
      Cd0AtomRefOk(a, sg)
    case Nv.Op.con{a, b}:
      Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg)
    case Nv.Op.unpair{a}:
      Cd0AtomRefOk(a, sg)

def OpsListRefOk(ops: List<&2, Nv.Op>, +sg: Nm.Trie<Nv.Sig>) -> Bool:
  match ops:
    case Nil{}:
      True{}
    case Con{o, rest}:
      OpRefOk(o, sg) && OpsListRefOk(rest, sg)

def OpsRefOk(o: Nv.Ops, +sg: Nm.Trie<Nv.Sig>) -> Bool:
  match o:
    case Nv.Ops{ops, a, _}:
      OpsListRefOk(ops, sg) && Cd0AtomRefOk(a, sg)

def SpineRefOk(p: Nv.Spine, +sg: Nm.Trie<Nv.Sig>) -> Bool:
  match p:
    case Nv.Spine.none{}:
      True{}
    case Nv.Spine.of{k, _, _}:
      Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))

def OutRefOk(o: Nv.Out, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>) -> Data:
  match o:
    case Nv.Out{_, c, r, a, p}:
      K.P2({Cd0RefOk(c, sg, pap) == True{} : Bool},
        K.P2({Cd0RefOk(r, sg, pap) == True{} : Bool},
          K.P2({Cd0RefOk(a, sg, pap) == True{} : Bool},
            {SpineRefOk(p, sg) == True{} : Bool})))

def ops.code.ref_ok(ops: List<&2, Nv.Op>, +c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ho: {OpsListRefOk(ops, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Ops.code(ops, c), sg, pap) == True{} : Bool}:
  match ops ho:
    case Nil{} _:
      hc
    case Con{Nv.Op.open{+a}, +rest} +h0:
      ops.code.ref_ok(rest, Cd0.Code.open{a, c}, sg, pap,
        K.and.r(Cd0AtomRefOk(a, sg), OpsListRefOk(rest, sg), h0),
        K.and.i(Cd0AtomRefOk(a, sg), Cd0RefOk(c, sg, pap), K.and.l(Cd0AtomRefOk(a, sg), OpsListRefOk(rest, sg), h0), hc))
    case Con{Nv.Op.con{+a, +b}, +rest} +h0:
      ops.code.ref_ok(rest, Cd0.Code.con{a, b, c}, sg, pap,
        K.and.r(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), OpsListRefOk(rest, sg), h0),
        K.and.i(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), Cd0RefOk(c, sg, pap),
          K.and.l(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), OpsListRefOk(rest, sg), h0), hc))
    case Con{Nv.Op.unpair{+a}, +rest} +h0:
      ops.code.ref_ok(rest, Cd0.Code.unpair{a, c}, sg, pap,
        K.and.r(Cd0AtomRefOk(a, sg), OpsListRefOk(rest, sg), h0),
        K.and.i(Cd0AtomRefOk(a, sg), Cd0RefOk(c, sg, pap), K.and.l(Cd0AtomRefOk(a, sg), OpsListRefOk(rest, sg), h0), hc))

def ops.entry.ref_ok(p: Nat, +e: Cd0.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +sg: Nm.Trie<Nv.Sig>,
  he: {Cd0AtomRefOk(e, sg) == True{} : Bool}, ho: {OpsListRefOk(ops, sg) == True{} : Bool}) ->
  {OpsRefOk(Nv.Ops.entry(p, e, n, ops), sg) == True{} : Bool}:
  match p:
    case 0n:
      K.and.i(Cd0AtomRefOk(e, sg) && OpsListRefOk(ops, sg), True{}, K.and.i(Cd0AtomRefOk(e, sg), OpsListRefOk(ops, sg), he, ho), {==})
    case 1n+q:
      ops.entry.ref_ok(q, Cd0.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, sg, {==}, K.and.i(Cd0AtomRefOk(e, sg), OpsListRefOk(ops, sg), he, ho))

def ops.rebuild.ref_ok(xs: List<&2, Cd0.Atom>, +b: Cd0.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +sg: Nm.Trie<Nv.Sig>,
  hxs: {Cd0AtomsRefOk(xs, sg) == True{} : Bool}, hb: {Cd0AtomRefOk(b, sg) == True{} : Bool}, ho: {OpsListRefOk(ops, sg) == True{} : Bool}) ->
  {OpsRefOk(Nv.Ops.rebuild(xs, b, n, ops), sg) == True{} : Bool}:
  match xs hxs:
    case Nil{} _:
      K.and.i(OpsListRefOk(ops, sg), Cd0AtomRefOk(b, sg), ho, hb)
    case Con{+x, +rest} +h0:
      ops.rebuild.ref_ok(rest, Cd0.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}, sg,
        K.and.r(Cd0AtomRefOk(x, sg), Cd0AtomsRefOk(rest, sg), h0), {==},
        K.and.i(Cd0AtomRefOk(x, sg) && Cd0AtomRefOk(b, sg), OpsListRefOk(ops, sg),
          K.and.i(Cd0AtomRefOk(x, sg), Cd0AtomRefOk(b, sg), K.and.l(Cd0AtomRefOk(x, sg), Cd0AtomsRefOk(rest, sg), h0), hb), ho))

def ops.trim.go.ref_ok(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, +e: Cd0.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +xs: List<&2, Cd0.Atom>, +sg: Nm.Trie<Nv.Sig>,
  he: {Cd0AtomRefOk(e, sg) == True{} : Bool}, ho: {OpsListRefOk(ops, sg) == True{} : Bool}, hxs: {Cd0AtomsRefOk(xs, sg) == True{} : Bool}) ->
  {OpsRefOk(Nv.Ops.trim.go(a, b, r, e, n, ops, xs), sg) == True{} : Bool}:
  match a b r:
    case _ _ 0n:
      ops.rebuild.ref_ok(xs, e, n, ops, sg, hxs, he, ho)
    case Con{True{}, a2} b2 1n+r2:
      ops.trim.go.ref_ok(a2, Nv.Mask.tail(b2), 1n+r2, Cd0.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd0.Atom.loc{n}, xs}, sg, {==},
        K.and.i(Cd0AtomRefOk(e, sg), OpsListRefOk(ops, sg), he, ho), hxs)
    case Con{False{}, a2} Con{True{}, b2} 1n+r2:
      ops.trim.go.ref_ok(a2, b2, r2, Cd0.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs, sg, {==},
        K.and.i(Cd0AtomRefOk(e, sg), OpsListRefOk(ops, sg), he, ho), hxs)
    case Con{False{}, a2} Con{False{}, b2} 1n+r2:
      ops.trim.go.ref_ok(a2, b2, 1n+r2, e, n, ops, xs, sg, he, ho, hxs)
    case Con{False{}, a2} Nil{} 1n+r2:
      ops.trim.go.ref_ok(a2, Nil{}, 1n+r2, e, n, ops, xs, sg, he, ho, hxs)
    case Nil{} _ 1n+_:
      ops.rebuild.ref_ok(xs, Cd0.Atom.nil{}, n, ops, sg, hxs, {==}, ho)

def ops.bind.ref_ok(has: Bool, +x: Cd0.Atom, +e: Cd0.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +sg: Nm.Trie<Nv.Sig>,
  hx: {Cd0AtomRefOk(x, sg) == True{} : Bool}, he: {Cd0AtomRefOk(e, sg) == True{} : Bool}, ho: {OpsListRefOk(ops, sg) == True{} : Bool}) ->
  {OpsRefOk(Nv.Ops.bind(has, x, e, n, ops), sg) == True{} : Bool}:
  match has:
    case True{}:
      K.and.i((Cd0AtomRefOk(x, sg) && Cd0AtomRefOk(e, sg)) && OpsListRefOk(ops, sg), True{},
        K.and.i(Cd0AtomRefOk(x, sg) && Cd0AtomRefOk(e, sg), OpsListRefOk(ops, sg), K.and.i(Cd0AtomRefOk(x, sg), Cd0AtomRefOk(e, sg), hx, he), ho), {==})
    case False{}:
      K.and.i(OpsListRefOk(ops, sg), Cd0AtomRefOk(e, sg), ho, he)

def code.enter.ref_ok(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +a: Cd0.Atom, +p: Cd0.Atom, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ha: {Cd0AtomRefOk(a, sg) == True{} : Bool}, hp: {Cd0AtomRefOk(p, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Code.enter(ds, me, a, p, c), sg, pap) == True{} : Bool}:
  match ds me:
    case Nil{} None{}:
      K.and.i(Cd0AtomRefOk(a, sg) && True{}, Cd0RefOk(c, sg, pap), K.and.i(Cd0AtomRefOk(a, sg), True{}, ha, {==}), hc)
    case Nil{} Some{_}:
      K.and.i(Cd0AtomRefOk(a, sg) && (Cd0AtomRefOk(p, sg) && True{}), Cd0RefOk(c, sg, pap),
        K.and.i(Cd0AtomRefOk(a, sg), Cd0AtomRefOk(p, sg) && True{}, ha, K.and.i(Cd0AtomRefOk(p, sg), True{}, hp, {==})), hc)
    case Con{_, _} _:
      K.and.i(Cd0AtomRefOk(a, sg) && (Cd0AtomRefOk(p, sg) && True{}), Cd0RefOk(c, sg, pap),
        K.and.i(Cd0AtomRefOk(a, sg), Cd0AtomRefOk(p, sg) && True{}, ha, K.and.i(Cd0AtomRefOk(p, sg), True{}, hp, {==})), hc)

def ops.enter.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +ds: List<&2, Nv.Pend>, +p: Cd0.Atom, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ho: {OpsRefOk(o, sg) == True{} : Bool}, hp: {Cd0AtomRefOk(p, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Ops.enter(me, o, ds, p, c), sg, pap) == True{} : Bool}:
  match o ho:
    case Nv.Ops{+ops, +a, _} +h0:
      ops.code.ref_ok(ops, Nv.Code.enter(ds, me, a, p, c), sg, pap,
        K.and.l(OpsListRefOk(ops, sg), Cd0AtomRefOk(a, sg), h0),
        code.enter.ref_ok(ds, me, a, p, c, sg, pap, K.and.r(OpsListRefOk(ops, sg), Cd0AtomRefOk(a, sg), h0), hp, hc))

def code.trim.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd0.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, +p: Cd0.Atom, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  he: {Cd0AtomRefOk(e, sg) == True{} : Bool}, hp: {Cd0AtomRefOk(p, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Code.trim(me, a, b, e, n, ds, p, c), sg, pap) == True{} : Bool}:
  ops.enter.ref_ok(me, Nv.Ops.trim(a, b, e, n, Nil{}), ds, p, c, sg, pap,
    ops.trim.go.ref_ok(a, b, Nv.Mask.gone(a, b), e, n, Nil{}, Nil{}, sg, he, {==}, {==}), hp, hc)

def code.wait.of.ref_ok(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd0.Code, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ho: {OpsRefOk(o, sg) == True{} : Bool}, hf: {Cd0RefOk(f, sg, pap) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Code.wait.of(o, a, b, f, c), sg, pap) == True{} : Bool}:
  match o ho:
    case Nv.Ops{+ops, +x, +n} +h0:
      +hx = K.and.r(OpsListRefOk(ops, sg), Cd0AtomRefOk(x, sg), h0)
      ops.code.ref_ok(ops, Cd0.Code.push{f, [x], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)}, sg, pap,
        K.and.l(OpsListRefOk(ops, sg), Cd0AtomRefOk(x, sg), h0),
        K.and.i(Cd0RefOk(f, sg, pap) && (Cd0AtomRefOk(x, sg) && True{}), Cd0RefOk(Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c), sg, pap),
          K.and.i(Cd0RefOk(f, sg, pap), Cd0AtomRefOk(x, sg) && True{}, hf, K.and.i(Cd0AtomRefOk(x, sg), True{}, hx, {==})),
          code.trim.ref_ok(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c, sg, pap, {==}, {==}, hc)))

def code.wait.ref_ok(+a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd0.Code, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  hf: {Cd0RefOk(f, sg, pap) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Code.wait(a, b, f, c), sg, pap) == True{} : Bool}:
  code.wait.of.ref_ok(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, sg, pap,
    ops.trim.go.ref_ok(a, b, Nv.Mask.gone(a, b), Nv.Atom.e(), 1n, Nil{}, Nil{}, sg, {==}, {==}, {==}), hf, hc)

def pend.args.ops.ref_ok(ds: List<&2, Nv.Pend>, +p: Cd0.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +sg: Nm.Trie<Nv.Sig>,
  hp: {Cd0AtomRefOk(p, sg) == True{} : Bool}, ho: {OpsListRefOk(ops, sg) == True{} : Bool}) ->
  {OpsRefOk(Nv.Pend.args.ops(ds, p, n, ops), sg) == True{} : Bool}:
  match ds:
    case Con{Nv.Pend.two{_}, _}:
      K.and.i(Cd0AtomRefOk(p, sg) && OpsListRefOk(ops, sg), True{}, K.and.i(Cd0AtomRefOk(p, sg), OpsListRefOk(ops, sg), hp, ho), {==})
    case Con{Nv.Pend.arg{_}, _}:
      K.and.i(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), ho, hp)
    case Con{Nv.Pend.field{_}, _}:
      K.and.i(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), ho, hp)
    case Con{Nv.Pend.fields{_, _}, _}:
      K.and.i(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), ho, hp)
    case Nil{}:
      K.and.i(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), ho, hp)

def pend.leaf.of.ref_ok(o: Nv.Ops, +t: Bool, +c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ho: {OpsRefOk(o, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Pend.leaf.of(o, t, c), sg, pap) == True{} : Bool}:
  match o ho:
    case Nv.Ops{+ops, +p, _} +h0:
      +hp = K.and.r(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), h0)
      ops.code.ref_ok(ops, Cd0.Code.push{Cd0.Code.apply{t, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [p], Cd0.Code.cut{[Nv.Atom.e()], c}}, sg, pap,
        K.and.l(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), h0),
        K.and.i(Cd0AtomRefOk(p, sg) && True{}, Cd0RefOk(c, sg, pap), K.and.i(Cd0AtomRefOk(p, sg), True{}, hp, {==}), hc))

def pend.leaf.ref_ok(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Pend.leaf(ds, me, c), sg, pap) == True{} : Bool}:
  match ds me:
    case Nil{} None{}:
      hc
    case Nil{} Some{_}:
      hc
    case Con{+d, +rest} _:
      pend.leaf.of.ref_ok(Nv.Pend.args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{d, rest}), c, sg, pap,
        pend.args.ops.ref_ok(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}, sg, {==}, {==}), hc)

def out.leaf.ref_ok(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Out,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ho: OutRefOk(o, sg, None{})) -> OutRefOk(Nv.Out.leaf(ds, me, o), sg, pap):
  match ds me o ho:
    case Nil{} None{} Nv.Out{_, +c, +r, +a, _} Tuple{hc, Tuple{hr, Tuple{ha, hp}}}:
      (cd0.ref_ok.weaken(c, sg, pap, hc), (cd0.ref_ok.weaken(r, sg, pap, hr), (cd0.ref_ok.weaken(a, sg, pap, ha), hp)))
    case Nil{} Some{+k} Nv.Out{_, +c, _, _, _} Tuple{hc, _}:
      +hc2 = cd0.ref_ok.weaken(c, sg, pap, hc)
      (hc2, (hc2, ({==}, {==})))
    case Con{+d, +rest} +me0 Nv.Out{_, +c, _, _, _} Tuple{hc, _}:
      +hl = pend.leaf.ref_ok(Con{d, rest}, me0, c, sg, pap, cd0.ref_ok.weaken(c, sg, pap, hc))
      (hl, (hl, ({==}, {==})))

def out.run.ref_ok(+s: List<&2, Bool>, +c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>,
  +hc: {Cd0RefOk(c, sg, None{}) == True{} : Bool}) ->
  OutRefOk(Nv.Out.run(s, c), sg, None{}):
  +hr : {Cd0RefOk(Cd0.Code.exp{c, [Nv.Atom.e()], Cd0.Code.ret{Cd0.Atom.loc{1n}}}, sg, None{}) == True{} : Bool} =
    K.and.i(Cd0RefOk(c, sg, None{}) && True{}, True{}, K.and.i(Cd0RefOk(c, sg, None{}), True{}, hc, {==}), {==})
  (hc, (hr, ({==}, {==})))

def fun.out.ref_ok(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +dead: Bool, +s: List<&2, Bool>, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +hc: {Cd0RefOk(c, sg, me) == True{} : Bool}) ->
  OutRefOk(Nv.Fun.out(ds, me, dead, s, c), sg, me):
  match ds me hc:
    case Nil{} None{} +hc0:
      +hclo : {Cd0RefOk(Cd0.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd0.Code.ret{Cd0.Atom.loc{1n}}}, sg, None{}) == True{} : Bool} =
        K.and.i(Cd0RefOk(c, sg, None{}) && True{}, True{}, K.and.i(Cd0RefOk(c, sg, None{}), True{}, hc0, {==}), {==})
      (hclo, (hclo, ({==}, {==})))
    case Nil{} Some{+k} +hc0:
      +hpap : {Cd0RefOk(Cd0.Code.pap{k, dead, Nv.Atom.all(), Cd0.Code.ret{Cd0.Atom.loc{3n}}}, sg, Some{k}) == True{} : Bool} =
        K.and.i(Sd.Name.is_eq(k, k) && True{}, True{}, K.and.i(Sd.Name.is_eq(k, k), True{}, Np.name.refl(k), {==}), {==})
      +h1 : {Cd0RefOk(Cd0.Code.more{Nv.Atom.p(), c, Cd0.Code.pap{k, dead, Nv.Atom.all(), Cd0.Code.ret{Cd0.Atom.loc{3n}}}}, sg, Some{k}) == True{} : Bool} =
        K.and.i(Cd0RefOk(c, sg, Some{k}), Cd0RefOk(Cd0.Code.pap{k, dead, Nv.Atom.all(), Cd0.Code.ret{Cd0.Atom.loc{3n}}}, sg, Some{k}), hc0, hpap)
      (h1, (h1, ({==}, {==})))
    case Con{_, _} _ +hc0:
      (hc0, (hc0, ({==}, {==})))

def lam.data.ref_ok(q: Bk.Quan, +x: Cd0.Atom, +c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  hx: {Cd0AtomRefOk(x, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Lam.data(q, x, c), sg, pap) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      hc
    case Bk.Quan.Q1{}:
      hc
    case Bk.Quan.Q2{}:
      K.and.i(Cd0AtomRefOk(x, sg), Cd0RefOk(c, sg, pap), hx, hc)

def lam.bind.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, +q: Bk.Quan, +s: List<&2, Bool>, +x: Cd0.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, +p: Cd0.Atom, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  +hx: {Cd0AtomRefOk(x, sg) == True{} : Bool}, hp: {Cd0AtomRefOk(p, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Lam.bind(me, q, s, x, n, ds, p, c), sg, pap) == True{} : Bool}:
  lam.data.ref_ok(q, x, Nv.Ops.enter(me, Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), ds, p, c), sg, pap, hx,
    ops.enter.ref_ok(me, Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), ds, p, c, sg, pap,
      ops.bind.ref_ok(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}, sg, hx, {==}, {==}), hp, hc))

def code.expect.ref_ok(dead: Bool, +a: Cd0.Atom, +c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ha: {Cd0AtomRefOk(a, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Code.expect(dead, a, c), sg, pap) == True{} : Bool}:
  match dead:
    case True{}:
      K.and.i(Cd0AtomRefOk(a, sg) && Cd0RefOk(c, sg, pap), True{}, K.and.i(Cd0AtomRefOk(a, sg), Cd0RefOk(c, sg, pap), ha, hc), {==})
    case False{}:
      K.and.i(Cd0AtomRefOk(a, sg) && True{}, Cd0RefOk(c, sg, pap), K.and.i(Cd0AtomRefOk(a, sg), True{}, ha, {==}), hc)

def lam.code.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, +q: Bk.Quan, ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Lam.code(me, q, ds, s, c), sg, pap) == True{} : Bool}:
  match ds:
    case Con{Nv.Pend.arg{_}, +rest}:
      code.expect.ref_ok(Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, Cd0.Code.open{Cd0.Atom.loc{4n}, Nv.Lam.bind(me, q, s, Cd0.Atom.loc{5n}, 7n, rest, Cd0.Atom.loc{6n}, c)}, sg, pap, {==},
        lam.bind.ref_ok(me, q, s, Cd0.Atom.loc{5n}, 7n, rest, Cd0.Atom.loc{6n}, c, sg, pap, {==}, {==}, hc))
    case Con{Nv.Pend.two{+t}, +rest}:
      lam.bind.ref_ok(me, q, s, Cd0.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd0.Atom.loc{8n}, c, sg, pap, {==}, {==}, hc)
    case Con{Nv.Pend.field{_}, +rest}:
      lam.bind.ref_ok(me, q, s, Cd0.Atom.loc{3n}, 5n, rest, Cd0.Atom.loc{4n}, c, sg, pap, {==}, {==}, hc)
    case Con{Nv.Pend.fields{_, _}, _}:
      {==}
    case Nil{}:
      {==}

def prj.code.ref_ok(ds: List<&2, Nv.Pend>, +c: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Prj.code(ds, c), sg, pap) == True{} : Bool}:
  match ds:
    case Con{Nv.Pend.arg{_}, _}:
      hc
    case Con{Nv.Pend.two{_}, _}:
      hc
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      hc
    case Con{Nv.Pend.fields{0n, _}, _}:
      {==}
    case Con{Nv.Pend.field{_}, _}:
      {==}
    case Nil{}:
      {==}

def atoms.from.ref_ok(n: Nat, +i: Nat, +xs: List<&2, Cd0.Atom>, +sg: Nm.Trie<Nv.Sig>,
  hxs: {Cd0AtomsRefOk(xs, sg) == True{} : Bool}) ->
  {Cd0AtomsRefOk(Nv.Atoms.from(n, i, xs), sg) == True{} : Bool}:
  match n:
    case 0n:
      hxs
    case 1n+p:
      atoms.from.ref_ok(p, 1n+i, Con{Cd0.Atom.loc{i}, xs}, sg, hxs)

def mat.case.code.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +s: List<&2, Bool>, +s2: List<&2, Bool>, +ds: List<&2, Nv.Pend>, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ho: {OpsRefOk(o, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Mat.case.code(me, o, s, s2, ds, c), sg, pap) == True{} : Bool}:
  match o ho:
    case Nv.Ops{+ops, +p, +n} +h0:
      ops.code.ref_ok(ops, Nv.Code.trim(me, s, s2, Nv.Atom.e(), n, ds, p, c), sg, pap,
        K.and.l(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), h0),
        code.trim.ref_ok(me, s, s2, Nv.Atom.e(), n, ds, p, c, sg, pap, {==}, K.and.r(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), h0), hc))

def mat.code.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Mode, +k: List<&2, Word(8n)>, +ds: List<&2, Nv.Pend>,
  +sh: List<&2, Bool>, +ch: Cd0.Code, +sm: List<&2, Bool>, +cm: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  hh: {Cd0RefOk(ch, sg, pap) == True{} : Bool}, hm: {Cd0RefOk(cm, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm), sg, pap) == True{} : Bool}:
  match o:
    case Nv.Mode.one{}:
      K.and.i(Cd0RefOk(Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 7n, Nv.Mat.hit(Nv.Mode.one{}, ds), Cd0.Atom.loc{6n}, ch), sg, pap),
        Cd0RefOk(Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 7n, Nv.Mat.miss(Nv.Mode.one{}, ds), Nv.Atom.p(), cm), sg, pap),
        code.trim.ref_ok(me, sh, sm, Nv.Atom.e(), 7n, Nv.Mat.hit(Nv.Mode.one{}, ds), Cd0.Atom.loc{6n}, ch, sg, pap, {==}, {==}, hh),
        code.trim.ref_ok(me, sm, sh, Nv.Atom.e(), 7n, Nv.Mat.miss(Nv.Mode.one{}, ds), Nv.Atom.p(), cm, sg, pap, {==}, {==}, hm))
    case Nv.Mode.two{}:
      K.and.i(Cd0RefOk(Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 9n, Nv.Mat.hit(Nv.Mode.two{}, ds), Cd0.Atom.loc{8n}, ch), sg, pap),
        Cd0RefOk(Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 11n, Nv.Mat.miss(Nv.Mode.two{}, ds), Cd0.Atom.loc{10n}, cm), sg, pap),
        code.trim.ref_ok(me, sh, sm, Nv.Atom.e(), 9n, Nv.Mat.hit(Nv.Mode.two{}, ds), Cd0.Atom.loc{8n}, ch, sg, pap, {==}, {==}, hh),
        code.trim.ref_ok(me, sm, sh, Nv.Atom.e(), 11n, Nv.Mat.miss(Nv.Mode.two{}, ds), Cd0.Atom.loc{10n}, cm, sg, pap, {==}, {==}, hm))
    case Nv.Mode.case{+n}:
      K.and.i(Cd0RefOk(Nv.Mat.case.code(me, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd0.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Nv.Mat.hit(Nv.Mode.case{n}, ds), ch), sg, pap),
        Cd0RefOk(Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 5n, Nv.Mat.miss(Nv.Mode.case{n}, ds), Nv.Atom.p(), cm), sg, pap),
        mat.case.code.ref_ok(me, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd0.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Nv.Mat.hit(Nv.Mode.case{n}, ds), ch, sg, pap,
          ops.rebuild.ref_ok(Nv.Atoms.from(n, 5n, Nil{}), Cd0.Atom.loc{4n}, Nat.add(5n, n), Nil{}, sg, atoms.from.ref_ok(n, 5n, Nil{}, sg, {==}), {==}, {==}), hh),
        code.trim.ref_ok(me, sm, sh, Nv.Atom.e(), 5n, Nv.Mat.miss(Nv.Mode.case{n}, ds), Nv.Atom.p(), cm, sg, pap, {==}, {==}, hm))
    case Nv.Mode.unit{}:
      code.enter.ref_ok(Nv.Mat.hit(Nv.Mode.unit{}, ds), me, Nv.Atom.e(), Nv.Atom.p(), ch, sg, pap, {==}, {==}, hh)
    case Nv.Mode.none{}:
      {==}

def call.arg.enter.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +x: Cd0.Atom, +ds: List<&2, Nv.Pend>, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ho: {OpsRefOk(o, sg) == True{} : Bool}, hx: {Cd0AtomRefOk(x, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Call.arg.enter(me, o, dead, s, v, x, ds, c), sg, pap) == True{} : Bool}:
  match o ho:
    case Nv.Ops{+ops, +p, +n} +h0:
      +hp = K.and.r(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), h0)
      ops.code.ref_ok(ops, Cd0.Code.con{x, p, Cd0.Code.con{Nv.Atom.flag(dead), Cd0.Atom.loc{n}, Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd0.Atom.loc{1n+n}, c)}}, sg, pap,
        K.and.l(OpsListRefOk(ops, sg), Cd0AtomRefOk(p, sg), h0),
        K.and.i(Cd0AtomRefOk(x, sg) && Cd0AtomRefOk(p, sg), Cd0RefOk(Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd0.Atom.loc{1n+n}, c), sg, pap),
          K.and.i(Cd0AtomRefOk(x, sg), Cd0AtomRefOk(p, sg), hx, hp),
          code.trim.ref_ok(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd0.Atom.loc{1n+n}, c, sg, pap, {==}, {==}, hc)))

def call.arg.found.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ho: {OpsRefOk(o, sg) == True{} : Bool}, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Call.arg.found(me, o, dead, s, v, t, ds, c), sg, pap) == True{} : Bool}:
  match o ho:
    case Nv.Ops{+ops, +x, +n} +h0:
      call.arg.enter.ref_ok(me, Nv.Pend.args.ops(ds, Nv.Atom.p(), n, ops), dead, s, v, x, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, c, sg, pap,
        pend.args.ops.ref_ok(ds, Nv.Atom.p(), n, ops, sg, {==}, K.and.l(OpsListRefOk(ops, sg), Cd0AtomRefOk(x, sg), h0)),
        K.and.r(OpsListRefOk(ops, sg), Cd0AtomRefOk(x, sg), h0), hc)

def call.arg.code.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, v: Maybe<&2, Nat>, +dead: Bool, +s: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>, hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Call.arg.code(me, v, dead, s, t, ds, c), sg, pap) == True{} : Bool}:
  match v:
    case Some{+i}:
      call.arg.found.ref_ok(me, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, Nv.Mask.one(i), t, ds, c, sg, pap,
        ops.entry.ref_ok(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}, sg, {==}, {==}), hc)
    case None{}:
      call.arg.found.ref_ok(me, Nv.Ops{Nil{}, Cd0.Atom.bad{}, 3n}, dead, s, Nil{}, t, ds, c, sg, pap, {==}, hc)

def call.arg.out.ref_ok(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +s: List<&2, Bool>, +c: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +hc: {Cd0RefOk(c, sg, me) == True{} : Bool}) ->
  OutRefOk(Nv.Call.arg.out(ds, me, s, c), sg, me):
  match ds me hc:
    case Nil{} None{} +hc0:
      out.run.ref_ok(s, Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.nil{}, Cd0.Atom.nil{}], c}, sg, hc0)
    case Nil{} Some{_} +hc0:
      (hc0, (hc0, ({==}, {==})))
    case Con{_, _} _ +hc0:
      (hc0, (hc0, ({==}, {==})))

def spine.call.ref_ok(ds: List<&2, Bool>, +l: Cd0.Atom, +n: Nat, +k: List<&2, Word(8n)>, +as: List<&2, Cd0.Atom>,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  hl: {Cd0AtomRefOk(l, sg) == True{} : Bool}, hk: {Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool},
  has: {Cd0AtomsRefOk(as, sg) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Spine.call(ds, l, n, k, as), sg, pap) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.and.i(Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), Cd0AtomsRefOk(as, sg), hk, has)
    case Con{+d, +rest}:
      K.and.i(Cd0AtomRefOk(l, sg), Cd0RefOk(Nv.Spine.call(rest, Cd0.Atom.loc{1n+n}, 2n+n, k, Con{Nv.Atom.flag(d), Con{Cd0.Atom.loc{n}, as}}), sg, pap),
        hl, spine.call.ref_ok(rest, Cd0.Atom.loc{1n+n}, 2n+n, k, Con{Nv.Atom.flag(d), Con{Cd0.Atom.loc{n}, as}}, sg, pap, {==}, hk, has))

def spine.args.ref_ok(ds: List<&2, Bool>, +sf: List<&2, Bool>, +a: Cd0.Code, +sx: List<&2, Bool>, +x: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  ha: {Cd0RefOk(a, sg, pap) == True{} : Bool}, hx: {Cd0RefOk(x, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Spine.args(ds, sf, a, sx, x), sg, pap) == True{} : Bool}:
  match ds:
    case Nil{}:
      hx
    case Con{_, _}:
      code.wait.ref_ok(sx, sf, Nv.Code.then(Nv.Spine.next(), x), a, sg, pap, hx, ha)

def spine.run.ref_ok(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +d: Bool, +a: Cd0.Code, +x: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  hk: {Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool},
  ha: {Cd0RefOk(a, sg, pap) == True{} : Bool}, hx: {Cd0RefOk(x, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Spine.run(ds, k, d, a, x), sg, pap) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.and.i((Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) && True{}) && True{}, Cd0RefOk(x, sg, pap),
        K.and.i(Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) && True{}, True{},
          K.and.i(Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), True{}, hk, {==}), {==}), hx)
    case Con{+e, +rest}:
      K.and.i(Cd0RefOk(Nv.Spine.call(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}), sg, pap) && True{}, Cd0RefOk(a, sg, pap),
        K.and.i(Cd0RefOk(Nv.Spine.call(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}), sg, pap), True{},
          spine.call.ref_ok(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}, sg, pap, {==}, hk, {==}), {==}), ha)

def code.pick.ref_ok(raw: Bool, +c: Cd0.Code, +r: Cd0.Code, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  hc: {Cd0RefOk(c, sg, pap) == True{} : Bool}, hr: {Cd0RefOk(r, sg, pap) == True{} : Bool}) ->
  {Cd0RefOk(Nv.Code.pick(raw, c, r), sg, pap) == True{} : Bool}:
  match raw:
    case True{}:
      hr
    case False{}:
      hc

def call.run.out.ref_ok(+dead: Bool, p: Nv.Spine, +sf: List<&2, Bool>, +cf: Cd0.Code, +af: Cd0.Code, +sx: List<&2, Bool>, +x: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>,
  hp: {SpineRefOk(p, sg) == True{} : Bool}, hcf: {Cd0RefOk(cf, sg, None{}) == True{} : Bool}, haf: {Cd0RefOk(af, sg, None{}) == True{} : Bool}, +hx: {Cd0RefOk(x, sg, None{}) == True{} : Bool}) ->
  OutRefOk(Nv.Call.run.out(dead, p, sf, cf, af, sx, x), sg, None{}):
  match p hp:
    case Nv.Spine.of{+k, +ds, 1n+_} +hk:
      +ha2 = spine.args.ref_ok(ds, sf, af, sx, x, sg, None{}, haf, hx)
      +hrun = spine.run.ref_ok(ds, k, dead, Nv.Spine.args(ds, sf, af, sx, x), x, sg, None{}, hk, ha2, hx)
      +hr : {Cd0RefOk(Cd0.Code.exp{Nv.Spine.run(ds, k, dead, Nv.Spine.args(ds, sf, af, sx, x), x), [Nv.Atom.e()], Cd0.Code.ret{Cd0.Atom.loc{1n}}}, sg, None{}) == True{} : Bool} =
        K.and.i(Cd0RefOk(Nv.Spine.run(ds, k, dead, Nv.Spine.args(ds, sf, af, sx, x), x), sg, None{}) && True{}, True{},
          K.and.i(Cd0RefOk(Nv.Spine.run(ds, k, dead, Nv.Spine.args(ds, sf, af, sx, x), x), sg, None{}), True{}, hrun, {==}), {==})
      (hrun, (hr, (ha2, hk)))
    case Nv.Spine.of{_, _, 0n} _:
      out.run.ref_ok(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd0.Code.app{dead, Cd0.Atom.loc{0n}, Cd0.Atom.loc{1n}}, x), cf), sg,
        code.wait.ref_ok(sx, sf, Nv.Code.then(Cd0.Code.app{dead, Cd0.Atom.loc{0n}, Cd0.Atom.loc{1n}}, x), cf, sg, None{}, hx, hcf))
    case Nv.Spine.none{} _:
      out.run.ref_ok(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd0.Code.app{dead, Cd0.Atom.loc{0n}, Cd0.Atom.loc{1n}}, x), cf), sg,
        code.wait.ref_ok(sx, sf, Nv.Code.then(Cd0.Code.app{dead, Cd0.Atom.loc{0n}, Cd0.Atom.loc{1n}}, x), cf, sg, None{}, hx, hcf))

def var.out.ref_ok(+i: Nat, t: Maybe<&2, Bool>, +sg: Nm.Trie<Nv.Sig>) -> OutRefOk(Nv.Var.out(i, t), sg, None{}):
  match t:
    case Some{False{}}:
      ({==}, ({==}, ({==}, {==})))
    case Some{True{}}:
      ({==}, ({==}, ({==}, {==})))
    case None{}:
      ({==}, ({==}, ({==}, {==})))

def ref.out.ref_ok(+k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>, +sg: Nm.Trie<Nv.Sig>,
  eg: {Nm.Trie.get(Nv.Sig, k, sg) == g : Maybe<&2, Nv.Sig>}) -> OutRefOk(Nv.Ref.out(k, g), sg, None{}):
  match g eg:
    case Some{Nv.Sig.fun{+n}} +e:
      +hf : {Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool} =
        (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Some{Nv.Sig.fun{n}}, e) : {Pl.Sig.is_fun(_) == True{} : Bool}; {==})
      (hf, (hf, ({==}, hf)))
    case Some{Nv.Sig.run{}} +e:
      +hr : {Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool} =
        (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Some{Nv.Sig.run{}}, e) : {Pl.Sig.is_run(_) == True{} : Bool}; {==})
      out.run.ref_ok(Nil{}, Cd0.Code.jump{k}, sg, hr)
    case None{} _:
      ({==}, ({==}, ({==}, {==})))

def let.dead.ref_ok(has: Bool, +sf: List<&2, Bool>, +cf: Cd0.Code, +sv: List<&2, Bool>, +rv: Cd0.Code, +sg: Nm.Trie<Nv.Sig>,
  hcf: {Cd0RefOk(cf, sg, None{}) == True{} : Bool}, hrv: {Cd0RefOk(rv, sg, None{}) == True{} : Bool}) ->
  OutRefOk(Nv.Let.dead(has, sf, cf, sv, rv), sg, None{}):
  match has:
    case True{}:
      out.run.ref_ok(Nv.Mask.or(Nv.Mask.tail(sf), sv),
        Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd0.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), rv), sg,
        code.wait.ref_ok(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd0.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), rv, sg, None{},
          lam.bind.ref_ok(None{}, Bk.Quan.Q0{}, sf, Cd0.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, sg, None{}, {==}, {==}, hcf), hrv))
    case False{}:
      out.run.ref_ok(Nv.Mask.tail(sf), cf, sg, hcf)

def let.out.ref_ok(q: Bk.Quan, v: Nv.Out, f: Nv.Out, +sg: Nm.Trie<Nv.Sig>,
  hv: OutRefOk(v, sg, None{}), hf: OutRefOk(f, sg, None{})) -> OutRefOk(Nv.Let.out(q, v, f), sg, None{}):
  match q v f hv hf:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _} Tuple{_, Tuple{hrv, _}} Tuple{hcf, _}:
      let.dead.ref_ok(Nv.Mask.head(sf), sf, cf, sv, rv, sg, hcf, hrv)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _} Tuple{hcv, _} Tuple{hcf, _}:
      out.run.ref_ok(Nv.Mask.or(Nv.Mask.tail(sf), sv),
        Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q1{}, sf, Cd0.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv), sg,
        code.wait.ref_ok(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q1{}, sf, Cd0.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv, sg, None{},
          lam.bind.ref_ok(None{}, Bk.Quan.Q1{}, sf, Cd0.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, sg, None{}, {==}, {==}, hcf), hcv))
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _} Tuple{hcv, _} Tuple{hcf, _}:
      out.run.ref_ok(Nv.Mask.or(Nv.Mask.tail(sf), sv),
        Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q2{}, sf, Cd0.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv), sg,
        code.wait.ref_ok(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q2{}, sf, Cd0.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv, sg, None{},
          lam.bind.ref_ok(None{}, Bk.Quan.Q2{}, sf, Cd0.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, sg, None{}, {==}, {==}, hcf), hcv))

def tup.out.of.ref_ok(v: Maybe<&2, Cd0.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, +ca: Cd0.Code, +ra: Cd0.Code, +sb: List<&2, Bool>, +cb: Cd0.Code, +rb: Cd0.Code,
  +sg: Nm.Trie<Nv.Sig>, hca: {Cd0RefOk(ca, sg, None{}) == True{} : Bool}, +hra: {Cd0RefOk(ra, sg, None{}) == True{} : Bool},
  hcb: {Cd0RefOk(cb, sg, None{}) == True{} : Bool}, hrb: {Cd0RefOk(rb, sg, None{}) == True{} : Bool}) ->
  OutRefOk(Nv.Tup.out.of(v, q, sa, ca, ra, sb, cb, rb), sg, None{}):
  match v:
    case Some{_}:
      ({==}, ({==}, ({==}, {==})))
    case None{}:
      (code.wait.ref_ok(sb, sa, Nv.Code.then(Cd0.Code.pair_b(q), cb), Nv.Code.pick(Cd0.Quan.is_dead(q), ca, ra), sg, None{}, hcb, code.pick.ref_ok(Cd0.Quan.is_dead(q), ca, ra, sg, None{}, hca, hra)),
       (code.wait.ref_ok(sb, sa, Nv.Code.then(Cd0.Code.pair_b(q), rb), ra, sg, None{}, hrb, hra), ({==}, {==})))

def app.out.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Call, +dead: Bool, +ds: List<&2, Nv.Pend>, f: Nv.Out, x: Nv.Out, +sg: Nm.Trie<Nv.Sig>,
  hf: OutRefOk(f, sg, Nv.Call.in_tree(o, me)), hx: OutRefOk(x, sg, None{})) ->
  OutRefOk(Nv.App.out(me, o, dead, ds, f, x), sg, me):
  match o f x hf hx:
    case Nv.Call.arg{+v, +t} Nv.Out{+s, +c, _, _, _} _ Tuple{hc, _} _:
      call.arg.out.ref_ok(ds, me, Nv.Call.arg.needs(v, s), Nv.Call.arg.code(me, v, dead, s, t, ds, c), sg,
        call.arg.code.ref_ok(me, v, dead, s, t, ds, c, sg, me, hc))
    case Nv.Call.run{} Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _} Tuple{hcf, Tuple{_, Tuple{haf, hp}}} Tuple{hcx, Tuple{hrx, _}}:
      out.leaf.ref_ok(ds, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), sg, me,
        call.run.out.ref_ok(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), sg, hp, hcf, haf, code.pick.ref_ok(dead, cx, rx, sg, None{}, hcx, hrx)))

def ann.out.ref_ok(ox: Nv.Out, +sg: Nm.Trie<Nv.Sig>, hx: OutRefOk(ox, sg, None{})) ->
  OutRefOk(Nv.Ann.out(ox), sg, None{}):
  match ox hx:
    case Nv.Out{+sx, +cx, _, _, _} Tuple{+hcx, _}:
      out.run.ref_ok(sx, cx, sg, hcx)

def min.out.ref_ok(oa: Nv.Out, ob: Nv.Out, +sg: Nm.Trie<Nv.Sig>,
  ha: OutRefOk(oa, sg, None{}), hb: OutRefOk(ob, sg, None{})) ->
  OutRefOk(Nv.Min.out(oa, ob), sg, None{}):
  match oa ob ha hb:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _} Tuple{hca, _} Tuple{hcb, _}:
      out.run.ref_ok(Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, Nv.Code.then(Cd0.Code.min{Cd0.Atom.loc{0n}, Cd0.Atom.loc{1n}}, cb), ca), sg,
        code.wait.ref_ok(sb, sa, Nv.Code.then(Cd0.Code.min{Cd0.Atom.loc{0n}, Cd0.Atom.loc{1n}}, cb), ca, sg, None{}, hcb, hca))

def lam.out.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, +q: Bk.Quan, ob: Nv.Out, +sg: Nm.Trie<Nv.Sig>,
  hb: OutRefOk(ob, sg, me)) -> OutRefOk(Nv.Lam.out(me, ds, q, ob), sg, me):
  match ob hb:
    case Nv.Out{+s, +c, _, _, _} Tuple{hc, _}:
      fun.out.ref_ok(ds, me, Cd0.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ds), s, c), sg, lam.code.ref_ok(me, q, Nv.Pend.some(ds), s, c, sg, me, hc))

def tup.out.ref_ok(+q: Bk.Quan, oa: Nv.Out, ob: Nv.Out, +sg: Nm.Trie<Nv.Sig>,
  ha: OutRefOk(oa, sg, None{}), hb: OutRefOk(ob, sg, None{})) ->
  OutRefOk(Nv.Tup.out(q, oa, ob), sg, None{}):
  match oa ob ha hb:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _} Tuple{hca, Tuple{hra, _}} Tuple{hcb, Tuple{hrb, _}}:
      tup.out.of.ref_ok(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, sg, hca, hra, hcb, hrb)

def prj.out.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, oh: Nv.Out, +sg: Nm.Trie<Nv.Sig>,
  hh: OutRefOk(oh, sg, me)) -> OutRefOk(Nv.Prj.out(me, ds, oh), sg, me):
  match oh hh:
    case Nv.Out{+s, +c, _, _, _} Tuple{hc, _}:
      fun.out.ref_ok(ds, me, False{}, s, Nv.Prj.code(Nv.Pend.some(ds), c), sg, prj.code.ref_ok(Nv.Pend.some(ds), c, sg, me, hc))

def mat.out.ref_ok(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, +o: Nv.Mode, +k: List<&2, Word(8n)>, oh: Nv.Out, om: Nv.Out, +sg: Nm.Trie<Nv.Sig>,
  hh: OutRefOk(oh, sg, me), hm: OutRefOk(om, sg, me)) -> OutRefOk(Nv.Mat.out(me, ds, o, k, oh, om), sg, me):
  match oh om hh hm:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _} Tuple{hch, _} Tuple{hcm, _}:
      fun.out.ref_ok(ds, me, False{}, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm), sg,
        mat.code.ref_ok(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm, sg, me, hch, hcm))

def rwt.out.ref_ok(oe: Nv.Out, of: Nv.Out, +sg: Nm.Trie<Nv.Sig>,
  he: OutRefOk(oe, sg, None{}), hf: OutRefOk(of, sg, None{})) ->
  OutRefOk(Nv.Rwt.out(oe, of), sg, None{}):
  match oe of he hf:
    case Nv.Out{+se, +ce, _, _, _} Nv.Out{+sf, +cf, _, _, _} Tuple{hce, _} Tuple{hcf, _}:
      out.run.ref_ok(Nv.Mask.or(se, sf), Nv.Code.wait(sf, se, Cd0.Code.rfl{Cd0.Atom.loc{1n}, Cd0.Code.cut{[Nv.Atom.e()], cf}}, ce), sg,
        code.wait.ref_ok(sf, se, Cd0.Code.rfl{Cd0.Atom.loc{1n}, Cd0.Code.cut{[Nv.Atom.e()], cf}}, ce, sg, None{}, hcf, hce))

def term.out.ref_ok(+sg: Nm.Trie<Nv.Sig>, t: Bk.Term, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>) ->
  OutRefOk(Nv.Term.out(sg, t, tn, me, hd, ds), sg, me):
  match t:
    case Bk.Term.Var{+i}:
      out.leaf.ref_ok(ds, me, Nv.Var.out(i, List.get(&2, Bool, tn, i)), sg, me, var.out.ref_ok(i, List.get(&2, Bool, tn, i), sg))
    case Bk.Term.Ref{+k}:
      out.leaf.ref_ok(ds, me, Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, sg)), sg, me, ref.out.ref_ok(k, Nm.Trie.get(Nv.Sig, k, sg), sg, {==}))
    case Bk.Term.Ann{+x, _}:
      out.leaf.ref_ok(ds, me, Nv.Ann.out(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), sg, me,
        ann.out.ref_ok(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), sg, term.out.ref_ok(sg, x, tn, None{}, None{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f}:
      out.leaf.ref_ok(ds, me, Nv.Let.out(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{})), sg, me,
        let.out.ref_ok(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}), sg,
          term.out.ref_ok(sg, v, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{})))
    case Bk.Term.Min{+a, +b}:
      out.leaf.ref_ok(ds, me, Nv.Min.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), sg, me,
        min.out.ref_ok(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}), sg,
          term.out.ref_ok(sg, a, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, b, tn, None{}, None{}, Nil{})))
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(ds)
      lam.out.ref_ok(me, ds, q, Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(q), ds1), tn}, me, None{}, Nv.Lam.rest(ds1)), sg,
        term.out.ref_ok(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(q), ds1), tn}, me, None{}, Nv.Lam.rest(ds1)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd0.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      app.out.ref_ok(me, o, dead, ds,
        Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)),
        Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), sg,
        term.out.ref_ok(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)),
        term.out.ref_ok(sg, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Tup{+q, +a, +b}:
      out.leaf.ref_ok(ds, me, Nv.Tup.out(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), sg, me,
        tup.out.ref_ok(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}), sg,
          term.out.ref_ok(sg, a, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, b, tn, None{}, None{}, Nil{})))
    case Bk.Term.Prj{+h}:
      prj.out.ref_ok(me, ds, Nv.Term.out(sg, h, tn, me, None{}, Nv.Prj.rest(Nv.Pend.some(ds))), sg,
        term.out.ref_ok(sg, h, tn, me, None{}, Nv.Prj.rest(Nv.Pend.some(ds))))
    case Bk.Term.Mat{+k, +h, +m}:
      +ds1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      mat.out.ref_ok(me, ds, o, k,
        Nv.Term.out(sg, h, tn, me, None{}, Nv.Mat.hit(o, ds1)),
        Nv.Term.out(sg, m, tn, me, None{}, Nv.Mat.miss(o, ds1)), sg,
        term.out.ref_ok(sg, h, tn, me, None{}, Nv.Mat.hit(o, ds1)),
        term.out.ref_ok(sg, m, tn, me, None{}, Nv.Mat.miss(o, ds1)))
    case Bk.Term.Efq{}:
      fun.out.ref_ok(ds, me, False{}, Nil{}, Cd0.Code.stuck{}, sg, {==})
    case Bk.Term.Lab{+k}:
      out.leaf.ref_ok(ds, me, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.lab{k}}), sg, me, ({==}, ({==}, ({==}, {==}))))
    case Bk.Term.Rfl{}:
      out.leaf.ref_ok(ds, me, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.rfl{}}), sg, me, ({==}, ({==}, ({==}, {==}))))
    case Bk.Term.Rwt{+e, _, +f}:
      out.leaf.ref_ok(ds, me, Nv.Rwt.out(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})), sg, me,
        rwt.out.ref_ok(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), sg,
          term.out.ref_ok(sg, e, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, f, tn, None{}, None{}, Nil{})))
    case Bk.Term.Typ{_}:
      out.leaf.ref_ok(ds, me, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, me, ({==}, ({==}, ({==}, {==}))))
    case Bk.Term.All{_, _, _}:
      out.leaf.ref_ok(ds, me, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, me, ({==}, ({==}, ({==}, {==}))))
    case Bk.Term.Sig{_, _, _}:
      out.leaf.ref_ok(ds, me, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, me, ({==}, ({==}, ({==}, {==}))))
    case Bk.Term.Enu{_}:
      out.leaf.ref_ok(ds, me, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, me, ({==}, ({==}, ({==}, {==}))))
    case Bk.Term.Eql{_, _, _}:
      out.leaf.ref_ok(ds, me, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, me, ({==}, ({==}, ({==}, {==}))))

# Flat preservation of reference invariants (code.flat.ref_ok)
# ------------------------------------------------------------

def SymRefOk(s: Fa.Sym, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat) -> Bool:
  match s:
    case Fa.Sym.atom{a}:
      FlAtomRefOk(a, sg, own_h, bound)
    case Fa.Sym.list{_, a, b}:
      SymRefOk(a, sg, own_h, bound) && SymRefOk(b, sg, own_h, bound)

def sym.ref_ok.mono(s: Fa.Sym, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  +hle: Le(b1, b2), h: {SymRefOk(s, sg, own_h, b1) == True{} : Bool}) ->
  {SymRefOk(s, sg, own_h, b2) == True{} : Bool}:
  match s h:
    case Fa.Sym.atom{+a} ha:
      fl.atom.ref_ok.mono(a, sg, own_h, b1, b2, hle, ha)
    case Fa.Sym.list{_, +a, +b} +h0:
      K.and.i(SymRefOk(a, sg, own_h, b2), SymRefOk(b, sg, own_h, b2),
        sym.ref_ok.mono(a, sg, own_h, b1, b2, hle, K.and.l(SymRefOk(a, sg, own_h, b1), SymRefOk(b, sg, own_h, b1), h0)),
        sym.ref_ok.mono(b, sg, own_h, b1, b2, hle, K.and.r(SymRefOk(a, sg, own_h, b1), SymRefOk(b, sg, own_h, b1), h0)))

def sym.at.ref_ok(s: Fa.Sym, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  h: {SymRefOk(s, sg, own_h, b) == True{} : Bool}) -> {FlAtomRefOk(Fa.Sym.at(s), sg, own_h, b) == True{} : Bool}:
  match s h:
    case Fa.Sym.atom{_} h0:
      h0
    case Fa.Sym.list{_, _, _} _:
      {==}

def EnvRefOk(env: Fa.Env(), +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat) -> Data:
  La.Levels.all(Fa.Sym, s => {SymRefOk(s, sg, own_h, b) == True{} : Bool}, env)

def tree.ref_ok.mono(t: Lv.Tree<Fa.Sym>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  +hle: Le(b1, b2), h: La.Tree.all(Fa.Sym, s => {SymRefOk(s, sg, own_h, b1) == True{} : Bool}, t)) ->
  La.Tree.all(Fa.Sym, s => {SymRefOk(s, sg, own_h, b2) == True{} : Bool}, t):
  match t h:
    case Lv.Tree.tip{} _:
      {==}
    case Lv.Tree.node{_, +x, +a, +b} Tuple{hx, Tuple{ha, hb}}:
      (sym.ref_ok.mono(x, sg, own_h, b1, b2, hle, hx),
       (tree.ref_ok.mono(a, sg, own_h, b1, b2, hle, ha), tree.ref_ok.mono(b, sg, own_h, b1, b2, hle, hb)))

def trees.ref_ok.mono(ts: Lv.Trees<Fa.Sym>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  +hle: Le(b1, b2), h: La.Trees.all(Fa.Sym, s => {SymRefOk(s, sg, own_h, b1) == True{} : Bool}, ts)) ->
  La.Trees.all(Fa.Sym, s => {SymRefOk(s, sg, own_h, b2) == True{} : Bool}, ts):
  match ts h:
    case Lv.Trees.nil{} _:
      {==}
    case Lv.Trees.con{_, +t, +rest} Tuple{ht, hr}:
      (tree.ref_ok.mono(t, sg, own_h, b1, b2, hle, ht), trees.ref_ok.mono(rest, sg, own_h, b1, b2, hle, hr))

def env.ref_ok.mono(env: Fa.Env(), +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b1: Nat, +b2: Nat,
  hle: Le(b1, b2), h: EnvRefOk(env, sg, own_h, b1)) -> EnvRefOk(env, sg, own_h, b2):
  match env h:
    case Lv.Levels{_, +ts} hts:
      trees.ref_ok.mono(ts, sg, own_h, b1, b2, hle, hts)

def env.sym.ref_ok(+env: Fa.Env(), a: Cd0.Atom, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  henv: EnvRefOk(env, sg, own_h, b), ha: {Cd0AtomRefOk(a, sg) == True{} : Bool}) ->
  {SymRefOk(Fa.Env.sym(env, a), sg, own_h, b) == True{} : Bool}:
  match a ha:
    case Cd0.Atom.loc{+i} _:
      La.at(Fa.Sym, s => {SymRefOk(s, sg, own_h, b) == True{} : Bool}, env, i, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv)
    case Cd0.Atom.lab{_} _:
      {==}
    case Cd0.Atom.rfl{} _:
      {==}
    case Cd0.Atom.opq{} _:
      {==}
    case Cd0.Atom.nil{} _:
      {==}
    case Cd0.Atom.glo{+k} hfun:
      K.and.i(Bool.or(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k}, own_h), Nat.is_lt(0n, b)), Bool.and(True{}, Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)))), True{},
        Boo.or.r(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k}, own_h), Nat.is_lt(0n, b)), Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), hfun), {==})
    case Cd0.Atom.bad{} _:
      {==}

def env.atom.ref_ok(+env: Fa.Env(), +a: Cd0.Atom, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  henv: EnvRefOk(env, sg, own_h, b), ha: {Cd0AtomRefOk(a, sg) == True{} : Bool}) ->
  {FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, b) == True{} : Bool}:
  sym.at.ref_ok(Fa.Env.sym(env, a), sg, own_h, b, env.sym.ref_ok(env, a, sg, own_h, b, henv, ha))

def env.atoms.ref_ok(+env: Fa.Env(), as: List<&2, Cd0.Atom>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  +henv: EnvRefOk(env, sg, own_h, b), has: {Cd0AtomsRefOk(as, sg) == True{} : Bool}) ->
  {FlAtomsRefOk(Fa.Atoms.flat(env, as), sg, own_h, b) == True{} : Bool}:
  match as has:
    case Nil{} _:
      {==}
    case Con{+a, +rest} +h0:
      K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, b), FlAtomsRefOk(Fa.Atoms.flat(env, rest), sg, own_h, b),
        env.atom.ref_ok(env, a, sg, own_h, b, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0AtomsRefOk(rest, sg), h0)),
        env.atoms.ref_ok(env, rest, sg, own_h, b, henv, K.and.r(Cd0AtomRefOk(a, sg), Cd0AtomsRefOk(rest, sg), h0)))

def env.with.ref_ok(as: List<&2, Fl.Atom>, +env: Fa.Env(), +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  has: {FlAtomsRefOk(as, sg, own_h, b) == True{} : Bool}, henv: EnvRefOk(env, sg, own_h, b)) ->
  EnvRefOk(Fa.Env.with(as, env), sg, own_h, b):
  match as has:
    case Nil{} _:
      henv
    case Con{+a, +rest} +h0:
      env.with.ref_ok(rest, Fa.Env.push(env, Fa.Sym.atom{a}), sg, own_h, b,
        K.and.r(FlAtomRefOk(a, sg, own_h, b), FlAtomsRefOk(rest, sg, own_h, b), h0),
        La.push(Fa.Sym, s => {SymRefOk(s, sg, own_h, b) == True{} : Bool}, env, Fa.Sym.atom{a},
          K.and.l(FlAtomRefOk(a, sg, own_h, b), FlAtomsRefOk(rest, sg, own_h, b), h0), henv))

def env.levels.ref_ok(n: Nat, +i: Nat, +env: Fa.Env(), +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  henv: EnvRefOk(env, sg, own_h, b)) -> EnvRefOk(Fa.Env.levels(n, i, env), sg, own_h, b):
  match n:
    case 0n:
      henv
    case 1n+p:
      env.levels.ref_ok(p, 1n+i, Fa.Env.level(env, i), sg, own_h, b,
        La.push(Fa.Sym, s => {SymRefOk(s, sg, own_h, b) == True{} : Bool}, env, Fa.Sym.atom{Fl.Atom.loc{i}}, {==}, henv))

def env.cut.ref_ok(as: List<&2, Cd0.Atom>, +env: Fa.Env(), +new: Fa.Env(), +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  +henv: EnvRefOk(env, sg, own_h, b), hnew: EnvRefOk(new, sg, own_h, b), has: {Cd0AtomsRefOk(as, sg) == True{} : Bool}) ->
  EnvRefOk(Fa.Env.cut(as, env, new), sg, own_h, b):
  match as has:
    case Nil{} _:
      hnew
    case Con{+a, +rest} +h0:
      env.cut.ref_ok(rest, env, Fa.Env.push(new, Fa.Env.sym(env, a)), sg, own_h, b, henv,
        La.push(Fa.Sym, s => {SymRefOk(s, sg, own_h, b) == True{} : Bool}, new, Fa.Env.sym(env, a),
          env.sym.ref_ok(env, a, sg, own_h, b, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0AtomsRefOk(rest, sg), h0)), hnew),
        K.and.r(Cd0AtomRefOk(a, sg), Cd0AtomsRefOk(rest, sg), h0))

def CapsRefOk(r: Fa.Caps, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat) -> Data:
  match r:
    case Fa.Caps{as, env}:
      K.P2({FlAtomsRefOk(as, sg, own_h, b) == True{} : Bool}, {FlAtomsRefOk(env, sg, own_h, b) == True{} : Bool})

def caps.known.ref_ok(+v: Fl.Val, r: Fa.Caps, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  hv: {FlValRefOk(v, sg, own_h, b) == True{} : Bool}, hr: CapsRefOk(r, sg, own_h, b)) ->
  CapsRefOk(Fa.Caps.known(Fl.Atom.imm{v}, r), sg, own_h, b):
  match r hr:
    case Fa.Caps{_, +e0} Tuple{h1, h2}:
      (h1, K.and.i(FlValRefOk(v, sg, own_h, b), FlAtomsRefOk(e0, sg, own_h, b), hv, h2))

def caps.con.ref_ok(+j: Nat, +i: Nat, r: Fa.Caps, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  hr: CapsRefOk(r, sg, own_h, b)) ->
  CapsRefOk(Fa.Caps.con(Fl.Atom.loc{j}, Fl.Atom.loc{i}, r), sg, own_h, b):
  match r hr:
    case Fa.Caps{_, _} Tuple{h1, h2}:
      (h1, h2)

def caps.of.ref_ok(as: List<&2, Fl.Atom>, +i: Nat, +last: List<&2, Fl.Atom>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +b: Nat,
  has: {FlAtomsRefOk(as, sg, own_h, b) == True{} : Bool}, hlast: {FlAtomsRefOk(last, sg, own_h, b) == True{} : Bool}) ->
  CapsRefOk(Fa.Caps.of(as, i, last), sg, own_h, b):
  match as has:
    case Nil{} _:
      ({==}, hlast)
    case Con{Fl.Atom.imm{+v}, +rest} +h0:
      caps.known.ref_ok(v, Fa.Caps.of(rest, i, last), sg, own_h, b,
        K.and.l(FlValRefOk(v, sg, own_h, b), FlAtomsRefOk(rest, sg, own_h, b), h0),
        caps.of.ref_ok(rest, i, last, sg, own_h, b, K.and.r(FlValRefOk(v, sg, own_h, b), FlAtomsRefOk(rest, sg, own_h, b), h0), hlast))
    case Con{Fl.Atom.loc{+j}, +rest} h0:
      caps.con.ref_ok(j, i, Fa.Caps.of(rest, 1n+i, last), sg, own_h, b,
        caps.of.ref_ok(rest, 1n+i, last, sg, own_h, b, h0, hlast))

def FlatRefOk(r: Fa.Flat, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u0: Nat) -> Data:
  match r:
    case Fa.Flat{c, bs, u}:
      K.P2(Le(u0, u), K.P2({FlCodeRefOk(c, sg, own_h, u) == True{} : Bool}, {FlBlocksRefOk(bs, sg, own_h, u) == True{} : Bool}))

def flat.with.ref_ok(r: Fa.Flat, f: Fl.Code -> Fl.Code, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u0: Nat,
  hr: FlatRefOk(r, sg, own_h, u0),
  hf: @+c: Fl.Code -> @+u: Nat -> Le(u0, u) -> {FlCodeRefOk(c, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(f(c), sg, own_h, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Flat.with(r, f), sg, own_h, u0):
  match r hr:
    case Fa.Flat{+c, _, +u} Tuple{+hle, Tuple{hc, hbs}}:
      (hle, (Bwk.code.with.elim(k => {FlCodeRefOk(k, sg, own_h, u) == True{} : Bool}, c, f,
        _ => {==},
        +c0 => ec => hf(c0, u, hle, (%ec : {FlCodeRefOk(_, sg, own_h, u) == True{} : Bool}; hc))), hbs))

def code.or.ref_ok(+c: Fl.Code, +d: Fl.Code, f: Fl.Code -> Fl.Code -> Fl.Code, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  hc: {FlCodeRefOk(c, sg, own_h, u) == True{} : Bool}, hd: {FlCodeRefOk(d, sg, own_h, u) == True{} : Bool},
  hf: @+c0: Fl.Code -> @+d0: Fl.Code -> {FlCodeRefOk(c0, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(d0, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(f(c0, d0), sg, own_h, u) == True{} : Bool}) ->
  {FlCodeRefOk(Fa.Code.or(c, d, f), sg, own_h, u) == True{} : Bool}:
  Bwk.code.or.elim(k => {FlCodeRefOk(k, sg, own_h, u) == True{} : Bool}, c, d, f,
    _ => _ => {==},
    +c0 => +d0 => ec => ed => hf(c0, d0,
      (%ec : {FlCodeRefOk(_, sg, own_h, u) == True{} : Bool}; hc),
      (%ed : {FlCodeRefOk(_, sg, own_h, u) == True{} : Bool}; hd)))

def flat.or.of.ref_ok(r: Fa.Flat, +c: Fl.Code, f: Fl.Code -> Fl.Code -> Fl.Code, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u0: Nat, +u1: Nat,
  hle01: Le(u0, u1), hc: {FlCodeRefOk(c, sg, own_h, u1) == True{} : Bool}, hr: FlatRefOk(r, sg, own_h, u1),
  hf: @+u: Nat -> @+c0: Fl.Code -> @+d0: Fl.Code -> Le(u0, u) -> {FlCodeRefOk(c0, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(d0, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(f(c0, d0), sg, own_h, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Flat.or.of(r, c, f), sg, own_h, u0):
  match r hr:
    case Fa.Flat{+d, _, +u2} Tuple{+hle12, Tuple{hd, hbs}}:
      +hle02 = K.le.trans(u0, u1, u2, hle01, hle12)
      (hle02, (code.or.ref_ok(c, d, f, sg, own_h, u2, fl.code.ref_ok.mono(c, sg, own_h, u1, u2, hle12, hc), hd,
        +c0 => +d0 => h1 => h2 => hf(u2, c0, d0, hle02, h1, h2)), hbs))

def flat.or.ref_ok(r: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, f: Fl.Code -> Fl.Code -> Fl.Code,
  +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u0: Nat, hr: FlatRefOk(r, sg, own_h, u0),
  hnext: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Le(u0, u2) -> {FlBlocksRefOk(bs2, sg, own_h, u2) == True{} : Bool} -> FlatRefOk(next(bs2, u2), sg, own_h, u2),
  hf: @+u: Nat -> @+c0: Fl.Code -> @+d0: Fl.Code -> Le(u0, u) -> {FlCodeRefOk(c0, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(d0, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(f(c0, d0), sg, own_h, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Flat.or(r, next, f), sg, own_h, u0):
  match r hr:
    case Fa.Flat{+c, +bs1, +u1} Tuple{+hle, Tuple{hc, hbs}}:
      flat.or.of.ref_ok(next(bs1, u1), c, f, sg, own_h, u0, u1, hle, hc, hnext(bs1, u1, hle, hbs), hf)

def home.fn.def.ref_ok(+s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +sg: Nm.Trie<Nv.Sig>) ->
  {FnRefOk(Nt.Fn.def{s, k, u}, sg, Nt.Home.def{s, k}, 1n+u) == True{} : Bool}:
  Boo.or.l(Bool.and(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), Nat.is_lt(u, 1n+u)),
    Bool.and(Nat.is_eq(u, 0n), SideSigOk(s, Nm.Trie.get(Nv.Sig, k, sg))),
    K.and.i(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), Nat.is_lt(u, 1n+u),
      home.refl(Nt.Home.def{s, k}), K.le.lt(u, 1n+u, K.le.refl(1n+u))))

def flat.block.ref_ok.end(r2: Fa.Flat, +u0: Nat, +u1: Nat, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home,
  hle1: Le(u0, u1), res: FlatRefOk(r2, sg, own_h, u1)) -> FlatRefOk(r2, sg, own_h, u0):
  match r2 res:
    case Fa.Flat{_, _, +u2} Tuple{hle2, hrest}:
      (K.le.trans(u0, u1, u2, hle1, hle2), hrest)

def flat.block.ref_ok(r: Fa.Flat, +s: Nt.Side, +k: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +w: Fl.Way, +n: Nat,
  next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, +sg: Nm.Trie<Nv.Sig>, +u0: Nat,
  hr: FlatRefOk(r, sg, Nt.Home.def{s, k}, u0),
  hnext: @+f: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Le(u0, u2) ->
    {FnRefOk(f, sg, Nt.Home.def{s, k}, u2) == True{} : Bool} ->
    {FlBlocksRefOk(bs2, sg, Nt.Home.def{s, k}, u2) == True{} : Bool} ->
    FlatRefOk(next(f, bs2, u2), sg, Nt.Home.def{s, k}, u2)) ->
  FlatRefOk(Fa.Flat.block(r, Fa.Place{Nt.Home.def{s, k}, ns}, w, n, next), sg, Nt.Home.def{s, k}, u0):
  match r hr:
    case Fa.Flat{+c, +bs1, +u1} Tuple{+hle, Tuple{hc, hbs}}:
      +own_h : Nt.Home = Nt.Home.def{s, k}
      +hle1 = K.le.succ(u0, u1, hle)
      +hstep = K.le.succ(u1, u1, K.le.refl(u1))
      +hbs2 : {FlBlocksRefOk(Con{Fl.Block{Nt.Fn.def{s, k, u1}, w, n, c}, bs1}, sg, own_h, 1n+u1) == True{} : Bool} =
        K.and.i(FlCodeRefOk(c, sg, own_h, 1n+u1), FlBlocksRefOk(bs1, sg, own_h, 1n+u1),
          fl.code.ref_ok.mono(c, sg, own_h, u1, 1n+u1, hstep, hc),
          fl.blocks.ref_ok.mono(bs1, sg, own_h, u1, 1n+u1, hstep, hbs))
      flat.block.ref_ok.end(next(Nt.Fn.def{s, k, u1}, Con{Fl.Block{Nt.Fn.def{s, k, u1}, w, n, c}, bs1}, 1n+u1), u0, 1n+u1, sg, own_h, hle1,
        hnext(Nt.Fn.def{s, k, u1}, Con{Fl.Block{Nt.Fn.def{s, k, u1}, w, n, c}, bs1}, 1n+u1, hle1, home.fn.def.ref_ok(s, k, u1, sg), hbs2))

def flat.hold.ref_ok(as: List<&2, Fl.Atom>, +w: Fl.Val, +o: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Fa.Flat,
  +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u0: Nat,
  hw: {FlValRefOk(w, sg, own_h, u0) == True{} : Bool}, ho: {FlOpRefOk(o, sg, own_h, u0) == True{} : Bool},
  hrest: @+a: Fl.Atom -> @+n2: Nat -> {FlAtomRefOk(a, sg, own_h, u0) == True{} : Bool} -> FlatRefOk(rest(a, n2), sg, own_h, u0)) ->
  FlatRefOk(Fa.Flat.hold(as, w, o, n, rest), sg, own_h, u0):
  match as:
    case Nil{}:
      hrest(Fl.Atom.imm{w}, n, hw)
    case Con{_, _}:
      flat.with.ref_ok(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c}, sg, own_h, u0, hrest(Fl.Atom.loc{n}, 1n+n, {==}),
        +c => +u => hle => hc => K.and.i(FlOpRefOk(o, sg, own_h, u), FlCodeRefOk(c, sg, own_h, u), fl.op.ref_ok.mono(o, sg, own_h, u0, u, hle, ho), hc))

def flat.push.ref_ok(r: Fa.Caps, +s: Nt.Side, +k: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>,
  +f_code: Cd0.Code, +d_code: Cd0.Code, +env0: Fa.Env(), +n0: Nat, +bs0: List<&2, Fl.Block>,
  +sg: Nm.Trie<Nv.Sig>, +u0: Nat,
  hr: CapsRefOk(r, sg, Nt.Home.def{s, k}, u0),
  hbody: @+env: List<&2, Fl.Atom> -> @+n: Nat -> {FlAtomsRefOk(env, sg, Nt.Home.def{s, k}, u0) == True{} : Bool} ->
    FlatRefOk(Fa.Code.flat(f_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.of(env), n, bs0, u0), sg, Nt.Home.def{s, k}, u0),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Le(u0, u2) -> {FlBlocksRefOk(bs2, sg, Nt.Home.def{s, k}, u2) == True{} : Bool} ->
    FlatRefOk(Fa.Code.flat(d_code, Fa.Place{Nt.Home.def{s, k}, ns}, env0, n0, bs2, u2), sg, Nt.Home.def{s, k}, u2)) ->
  FlatRefOk(Fa.Flat.push(r, Fa.Place{Nt.Home.def{s, k}, ns},
    as2 => n2 => Fa.Code.flat(f_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.of(as2), n2, bs0, u0),
    bs2 => u2 => Fa.Code.flat(d_code, Fa.Place{Nt.Home.def{s, k}, ns}, env0, n0, bs2, u2)), sg, Nt.Home.def{s, k}, u0):
  match r hr:
    case Fa.Caps{+as, +env} Tuple{has, henv}:
      +own_h : Nt.Home = Nt.Home.def{s, k}
      +n = Nat.add(1n, List.length(&2, Fl.Atom, as))
      flat.block.ref_ok(Fa.Code.flat(f_code, Fa.Place{own_h, ns}, Fa.Env.of(env), n, bs0, u0), s, k, ns, Fl.Way.frame{}, n,
        f => bs => u => Fa.Flat.with(Fa.Code.flat(d_code, Fa.Place{own_h, ns}, env0, n0, bs, u), c => Fl.Code.push{f, as, c}), sg, u0,
        hbody(env, n, henv),
        +f => +bs2 => +u2 => +hle => hf => hbs2 =>
          flat.with.ref_ok(Fa.Code.flat(d_code, Fa.Place{own_h, ns}, env0, n0, bs2, u2), c => Fl.Code.push{f, as, c}, sg, own_h, u2, hrest(bs2, u2, hle, hbs2),
            +c => +u3 => +hle23 => hc =>
              K.and.i(FnRefOk(f, sg, own_h, u3) && FlAtomsRefOk(as, sg, own_h, u3), FlCodeRefOk(c, sg, own_h, u3),
                K.and.i(FnRefOk(f, sg, own_h, u3), FlAtomsRefOk(as, sg, own_h, u3),
                  fn.ref_ok.mono(f, sg, own_h, u2, u3, hle23, hf),
                  fl.atoms.ref_ok.mono(as, sg, own_h, u0, u3, K.le.trans(u0, u2, u3, hle, hle23), has)), hc)))

def flat.clo.ref_ok(r: Fa.Caps, +s: Nt.Side, +k: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +d: Bool, +n: Nat,
  +f_code: Cd0.Code, +d_code: Cd0.Code, +env0: Fa.Env(), +bs0: List<&2, Fl.Block>,
  +sg: Nm.Trie<Nv.Sig>, +u0: Nat,
  hr: CapsRefOk(r, sg, Nt.Home.def{s, k}, u0),
  hbody: @+env: List<&2, Fl.Atom> -> @+m: Nat -> {FlAtomsRefOk(env, sg, Nt.Home.def{s, k}, u0) == True{} : Bool} ->
    FlatRefOk(Fa.Code.flat(f_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.of(env), m, bs0, u0), sg, Nt.Home.def{s, k}, u0),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+a: Fl.Atom -> @+n2: Nat -> Le(u0, u2) ->
    {FlBlocksRefOk(bs2, sg, Nt.Home.def{s, k}, u2) == True{} : Bool} -> {FlAtomRefOk(a, sg, Nt.Home.def{s, k}, u2) == True{} : Bool} ->
    FlatRefOk(Fa.Code.flat(d_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.push(env0, Fa.Sym.atom{a}), n2, bs2, u2), sg, Nt.Home.def{s, k}, u2)) ->
  FlatRefOk(Fa.Flat.clo(r, Fa.Place{Nt.Home.def{s, k}, ns}, d, n,
    as2 => n2 => Fa.Code.flat(f_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.of(as2), n2, bs0, u0),
    bs2 => u2 => a => n2 => Fa.Code.flat(d_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.push(env0, Fa.Sym.atom{a}), n2, bs2, u2)), sg, Nt.Home.def{s, k}, u0):
  match r hr:
    case Fa.Caps{+as, +env} Tuple{has, henv}:
      +own_h : Nt.Home = Nt.Home.def{s, k}
      +m = Nat.add(1n, List.length(&2, Fl.Atom, as))
      flat.block.ref_ok(Fa.Code.flat(f_code, Fa.Place{own_h, ns}, Fa.Env.of(env), m, bs0, u0), s, k, ns, Fl.Way.fun{d}, m,
        +f => bs => u => Fa.Flat.hold(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n,
          a => n2 => Fa.Code.flat(d_code, Fa.Place{own_h, ns}, Fa.Env.push(env0, Fa.Sym.atom{a}), n2, bs, u)), sg, u0,
        hbody(env, m, henv),
        +f => +bs2 => +u2 => +hle => +hf => hbs2 =>
          flat.hold.ref_ok(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n,
            a => n2 => Fa.Code.flat(d_code, Fa.Place{own_h, ns}, Fa.Env.push(env0, Fa.Sym.atom{a}), n2, bs2, u2), sg, own_h, u2,
            K.and.i(FnRefOk(f, sg, own_h, u2), True{}, hf, {==}),
            K.and.i(FnRefOk(f, sg, own_h, u2), FlAtomsRefOk(as, sg, own_h, u2), hf, fl.atoms.ref_ok.mono(as, sg, own_h, u0, u2, hle, has)),
            +a => +n2 => ha => hrest(bs2, u2, a, n2, hle, hbs2, ha)))

def flat.exp.ref_ok(r: Fa.Caps, +s: Nt.Side, +k: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +n: Nat,
  +f_code: Cd0.Code, +d_code: Cd0.Code, +env0: Fa.Env(), +bs0: List<&2, Fl.Block>,
  +sg: Nm.Trie<Nv.Sig>, +u0: Nat,
  hr: CapsRefOk(r, sg, Nt.Home.def{s, k}, u0),
  hbody: @+env: List<&2, Fl.Atom> -> @+m: Nat -> {FlAtomsRefOk(env, sg, Nt.Home.def{s, k}, u0) == True{} : Bool} ->
    FlatRefOk(Fa.Code.flat(f_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.of(env), m, bs0, u0), sg, Nt.Home.def{s, k}, u0),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+a: Fl.Atom -> @+n2: Nat -> Le(u0, u2) ->
    {FlBlocksRefOk(bs2, sg, Nt.Home.def{s, k}, u2) == True{} : Bool} -> {FlAtomRefOk(a, sg, Nt.Home.def{s, k}, u2) == True{} : Bool} ->
    FlatRefOk(Fa.Code.flat(d_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.push(env0, Fa.Sym.atom{a}), n2, bs2, u2), sg, Nt.Home.def{s, k}, u2)) ->
  FlatRefOk(Fa.Flat.exp(r, Fa.Place{Nt.Home.def{s, k}, ns}, n,
    as2 => n2 => Fa.Code.flat(f_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.of(as2), n2, bs0, u0),
    bs2 => u2 => a => n2 => Fa.Code.flat(d_code, Fa.Place{Nt.Home.def{s, k}, ns}, Fa.Env.push(env0, Fa.Sym.atom{a}), n2, bs2, u2)), sg, Nt.Home.def{s, k}, u0):
  match r hr:
    case Fa.Caps{+as, +env} Tuple{has, henv}:
      +own_h : Nt.Home = Nt.Home.def{s, k}
      +m = List.length(&2, Fl.Atom, as)
      flat.block.ref_ok(Fa.Code.flat(f_code, Fa.Place{own_h, ns}, Fa.Env.of(env), m, bs0, u0), s, k, ns, Fl.Way.exp{}, m,
        +f => bs => u => Fa.Flat.hold(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n,
          a => n2 => Fa.Code.flat(d_code, Fa.Place{own_h, ns}, Fa.Env.push(env0, Fa.Sym.atom{a}), n2, bs, u)), sg, u0,
        hbody(env, m, henv),
        +f => +bs2 => +u2 => +hle => +hf => hbs2 =>
          flat.hold.ref_ok(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n,
            a => n2 => Fa.Code.flat(d_code, Fa.Place{own_h, ns}, Fa.Env.push(env0, Fa.Sym.atom{a}), n2, bs2, u2), sg, own_h, u2,
            K.and.i(FnRefOk(f, sg, own_h, u2), True{}, hf, {==}),
            K.and.i(FnRefOk(f, sg, own_h, u2), FlAtomsRefOk(as, sg, own_h, u2), hf, fl.atoms.ref_ok.mono(as, sg, own_h, u0, u2, hle, has)),
            +a => +n2 => ha => hrest(bs2, u2, a, n2, hle, hbs2, ha)))

def flat.open.ref_ok(sym: Fa.Sym, +n: Nat, body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat,
  +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u0: Nat,
  hsym: {SymRefOk(sym, sg, own_h, u0) == True{} : Bool},
  hbody: @+a: Fa.Sym -> @+b: Fa.Sym -> @+n2: Nat -> {SymRefOk(a, sg, own_h, u0) == True{} : Bool} -> {SymRefOk(b, sg, own_h, u0) == True{} : Bool} -> FlatRefOk(body(a, b, n2), sg, own_h, u0)) ->
  FlatRefOk(Fa.Flat.open(sym, n, body), sg, own_h, u0):
  match sym hsym:
    case Fa.Sym.list{_, +a, +b} +h0:
      hbody(a, b, n, K.and.l(SymRefOk(a, sg, own_h, u0), SymRefOk(b, sg, own_h, u0), h0), K.and.r(SymRefOk(a, sg, own_h, u0), SymRefOk(b, sg, own_h, u0), h0))
    case Fa.Sym.atom{+a} ha:
      flat.with.ref_ok(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, sg, own_h, u0,
        hbody(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n, {==}, {==}),
        +c => +u => hle => hc => K.and.i(FlAtomRefOk(a, sg, own_h, u), FlCodeRefOk(c, sg, own_h, u), fl.atom.ref_ok.mono(a, sg, own_h, u0, u, hle, ha), hc))

def split.code.if.ref_ok(st: Bool, +q: Bool, +a: Fl.Atom, +d: Fl.Code, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  ha: {FlAtomRefOk(a, sg, own_h, u) == True{} : Bool}, hd: {FlCodeRefOk(d, sg, own_h, u) == True{} : Bool}) ->
  {FlCodeRefOk(Fa.Split.code.if(st, q, a, d), sg, own_h, u) == True{} : Bool}:
  match st:
    case True{}:
      K.and.i(FlAtomRefOk(a, sg, own_h, u), FlCodeRefOk(d, sg, own_h, u), ha, hd)
    case False{}:
      K.and.i(FlAtomRefOk(a, sg, own_h, u), FlCodeRefOk(d, sg, own_h, u), ha, hd)

def atoms.list.ref_ok(as: List<&2, Fl.Atom>, +n: Nat, go: Fl.Atom -> Nat -> Fl.Code, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  has: {FlAtomsRefOk(as, sg, own_h, u) == True{} : Bool},
  hgo: @+a: Fl.Atom -> @+m: Nat -> {FlAtomRefOk(a, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(go(a, m), sg, own_h, u) == True{} : Bool}) ->
  {FlCodeRefOk(Fa.Atoms.list(as, n, go), sg, own_h, u) == True{} : Bool}:
  match as has:
    case Nil{} _:
      hgo(Fl.Atom.imm{Fl.Val.nil{}}, n, {==})
    case Con{+a, +rest} +h0:
      +ha = K.and.l(FlAtomRefOk(a, sg, own_h, u), FlAtomsRefOk(rest, sg, own_h, u), h0)
      atoms.list.ref_ok(rest, n, p => +m => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{m}, 1n+m)}, sg, own_h, u,
        K.and.r(FlAtomRefOk(a, sg, own_h, u), FlAtomsRefOk(rest, sg, own_h, u), h0),
        +p => +m => hp => K.and.i(FlAtomRefOk(a, sg, own_h, u) && FlAtomRefOk(p, sg, own_h, u), FlCodeRefOk(go(Fl.Atom.loc{m}, 1n+m), sg, own_h, u),
          K.and.i(FlAtomRefOk(a, sg, own_h, u), FlAtomRefOk(p, sg, own_h, u), ha, hp), hgo(Fl.Atom.loc{m}, 1n+m, {==})))

def MaybeAtomsRefOk(m: Maybe<&2, List<&2, Fl.Atom>>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat) -> Data:
  match m:
    case Some{xs}:
      {FlAtomsRefOk(xs, sg, own_h, u) == True{} : Bool}
    case None{}:
      Unit

def atoms.fit.ref_ok.if(ok: Bool, m: Maybe<&2, List<&2, Fl.Atom>>, +x: Fl.Atom, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  hx: {FlAtomRefOk(x, sg, own_h, u) == True{} : Bool},
  hr: MaybeAtomsRefOk(m, sg, own_h, u)) ->
  MaybeAtomsRefOk(Fa.Atoms.fit.con(ok, x, m), sg, own_h, u):
  match ok m hr:
    case True{} Some{+xs} hxs:
      K.and.i(FlAtomRefOk(x, sg, own_h, u), FlAtomsRefOk(xs, sg, own_h, u), hx, hxs)
    case True{} None{} _:
      Unit{}
    case False{} _ _:
      Unit{}

def atoms.fit.ref_ok(ds: List<&2, Bool>, as: List<&2, Fl.Atom>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  has: {FlAtomsRefOk(as, sg, own_h, u) == True{} : Bool}) ->
  MaybeAtomsRefOk(Fa.Atoms.fit(ds, as), sg, own_h, u):
  match ds as has:
    case Nil{} Nil{} _:
      {==}
    case Con{+d, +drest} Con{Fl.Atom.imm{Fl.Val.lab{+q}}, Con{+x, +as2}} +h0:
      +hx = K.and.l(FlAtomRefOk(x, sg, own_h, u), FlAtomsRefOk(as2, sg, own_h, u), h0)
      +hr = atoms.fit.ref_ok(drest, as2, sg, own_h, u, K.and.r(FlAtomRefOk(x, sg, own_h, u), FlAtomsRefOk(as2, sg, own_h, u), h0))
      atoms.fit.ref_ok.if(Sd.Name.is_eq(q, Cd0.Name.quan(d)), Fa.Atoms.fit(drest, as2), x, sg, own_h, u, hx, hr)
    case Nil{} Con{_, _} _:
      Unit{}
    case Con{_, _} Nil{} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.loc{_}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.lab{_}}, Nil{}} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.rfl{}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.opq{}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nil{}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.tup{_, _, _}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.ctor{_, _}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.odd{_}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nat{_}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.u32{_}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.word{_, _}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.fun{_, _}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.exp{_, _}}, _} _:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.con{_, _}}, _} _:
      Unit{}

def sig.fun.is_some(m: Maybe<&2, Nv.Sig>, h: {Pl.Sig.is_fun(m) == True{} : Bool}) ->
  {Maybe.is_some(&2, Nv.Sig, m) == True{} : Bool}:
  match m h:
    case Some{Nv.Sig.fun{_}} _:
      {==}
    case Some{Nv.Sig.run{}} _:
      {==}
    case None{} hf:
      hf

def sig.run.is_some(m: Maybe<&2, Nv.Sig>, h: {Pl.Sig.is_run(m) == True{} : Bool}) ->
  {Maybe.is_some(&2, Nv.Sig, m) == True{} : Bool}:
  match m h:
    case Some{Nv.Sig.run{}} _:
      {==}
    case Some{Nv.Sig.fun{_}} _:
      {==}
    case None{} hf:
      hf

def call.code.ref_ok(xs: Maybe<&2, List<&2, Fl.Atom>>, +k: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat,
  +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  hfun: {Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool},
  hxs: MaybeAtomsRefOk(xs, sg, own_h, u),
  has: {FlAtomsRefOk(as, sg, own_h, u) == True{} : Bool}) ->
  {FlCodeRefOk(Fa.Call.code(xs, k, as, n), sg, own_h, u) == True{} : Bool}:
  match xs hxs:
    case Some{+ys} hys:
      K.and.i(FnRefOk(Nt.Fn.call(k), sg, own_h, u), FlAtomsRefOk(ys, sg, own_h, u),
        Boo.or.r(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k}, own_h), Nat.is_lt(0n, u)),
          Maybe.is_some(&2, Nv.Sig, Nm.Trie.get(Nv.Sig, k, sg)), sig.fun.is_some(Nm.Trie.get(Nv.Sig, k, sg), hfun)), hys)
    case None{} _:
      +htree : {FnRefOk(Nt.Fn.tree(k), sg, own_h, u) == True{} : Bool} =
        Boo.or.r(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, own_h), Nat.is_lt(0n, u)),
          Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), hfun)
      atoms.list.ref_ok(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, sg, own_h, u, has,
        +p => +m => hp => K.and.i(FnRefOk(Nt.Fn.tree(k), sg, own_h, u), FlAtomRefOk(p, sg, own_h, u) && True{},
          htree, K.and.i(FlAtomRefOk(p, sg, own_h, u), True{}, hp, {==})))

def MaybeValRefOk(m: Maybe<&2, Fl.Val>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat) -> Data:
  match m:
    case Some{x}:
      {FlValRefOk(x, sg, own_h, u) == True{} : Bool}
    case None{}:
      Unit

def val.flat.ref_ok(v: Fl.Val, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat) ->
  MaybeValRefOk(Fc.Val.flat(v), sg, own_h, u):
  match v:
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.ctor{_, Fl.Val.nil{}}:
      {==}
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      Unit{}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def bind.val.flat.ref_ok(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat) ->
  MaybeValRefOk(Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))), sg, own_h, u):
  match m:
    case None{}:
      Unit{}
    case Some{+vs}:
      val.flat.ref_ok(Fl.Val.pack(k, vs), sg, own_h, u)

def lit.const.false.ref_ok(v: Cd0.Val, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat) ->
  MaybeValRefOk(Fc.Lit.const(v, False{}), sg, own_h, u):
  match v:
    case Cd0.Val.lab{_}:
      {==}
    case Cd0.Val.tup{Bk.Quan.Q1{}, Cd0.Val.lab{+k}, +b}:
      bind.val.flat.ref_ok(Fc.Lit.const(b, True{}), k, sg, own_h, u)
    case Cd0.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Cd0.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Cd0.Val.tup{Bk.Quan.Q1{}, Cd0.Val.rfl{}, _}:
      Unit{}
    case Cd0.Val.tup{Bk.Quan.Q1{}, Cd0.Val.opq{}, _}:
      Unit{}
    case Cd0.Val.tup{Bk.Quan.Q1{}, Cd0.Val.tup{_, _, _}, _}:
      Unit{}
    case Cd0.Val.tup{Bk.Quan.Q1{}, Cd0.Val.fun{_, _, _}, _}:
      Unit{}
    case Cd0.Val.tup{Bk.Quan.Q1{}, Cd0.Val.exp{_, _}, _}:
      Unit{}
    case Cd0.Val.tup{Bk.Quan.Q1{}, Cd0.Val.pap{_, _, _}, _}:
      Unit{}
    case Cd0.Val.tup{Bk.Quan.Q1{}, Cd0.Val.nil{}, _}:
      Unit{}
    case Cd0.Val.tup{Bk.Quan.Q1{}, Cd0.Val.con{_, _}, _}:
      Unit{}
    case Cd0.Val.rfl{}:
      Unit{}
    case Cd0.Val.opq{}:
      Unit{}
    case Cd0.Val.fun{_, _, _}:
      Unit{}
    case Cd0.Val.exp{_, _}:
      Unit{}
    case Cd0.Val.pap{_, _, _}:
      Unit{}
    case Cd0.Val.nil{}:
      Unit{}
    case Cd0.Val.con{_, _}:
      Unit{}

def lit.number.if.ref_ok(s: Nt.Special, +v: Cd0.Val, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat) ->
  MaybeValRefOk(Fc.Lit.number.if(s, z => Fc.Lit.const(v, False{})), sg, own_h, u):
  match s:
    case Nt.Special.none{}:
      Unit{}
    case Nt.Special.zero{}:
      lit.const.false.ref_ok(v, sg, own_h, u)
    case Nt.Special.succ{}:
      lit.const.false.ref_ok(v, sg, own_h, u)
    case Nt.Special.wnil{}:
      lit.const.false.ref_ok(v, sg, own_h, u)
    case Nt.Special.wcon{}:
      lit.const.false.ref_ok(v, sg, own_h, u)
    case Nt.Special.u32{}:
      lit.const.false.ref_ok(v, sg, own_h, u)

def lit.number.ref_ok(v: Cd0.Val, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat) ->
  MaybeValRefOk(Fc.Lit.number(v), sg, own_h, u):
  match v:
    case Cd0.Val.tup{+q, Cd0.Val.lab{+k}, +b}:
      lit.number.if.ref_ok(Nt.Special.of(k), Cd0.Val.tup{q, Cd0.Val.lab{k}, b}, sg, own_h, u)
    case Cd0.Val.tup{_, Cd0.Val.rfl{}, _}:
      Unit{}
    case Cd0.Val.tup{_, Cd0.Val.opq{}, _}:
      Unit{}
    case Cd0.Val.tup{_, Cd0.Val.tup{_, _, _}, _}:
      Unit{}
    case Cd0.Val.tup{_, Cd0.Val.fun{_, _, _}, _}:
      Unit{}
    case Cd0.Val.tup{_, Cd0.Val.exp{_, _}, _}:
      Unit{}
    case Cd0.Val.tup{_, Cd0.Val.pap{_, _, _}, _}:
      Unit{}
    case Cd0.Val.tup{_, Cd0.Val.nil{}, _}:
      Unit{}
    case Cd0.Val.tup{_, Cd0.Val.con{_, _}, _}:
      Unit{}
    case Cd0.Val.lab{_}:
      Unit{}
    case Cd0.Val.rfl{}:
      Unit{}
    case Cd0.Val.opq{}:
      Unit{}
    case Cd0.Val.fun{_, _, _}:
      Unit{}
    case Cd0.Val.exp{_, _}:
      Unit{}
    case Cd0.Val.pap{_, _, _}:
      Unit{}
    case Cd0.Val.nil{}:
      Unit{}
    case Cd0.Val.con{_, _}:
      Unit{}

def and.i.e(-a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def lit.or.ref_ok(x: Maybe<&2, Fl.Val>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code,
  +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  hx: MaybeValRefOk(x, sg, own_h, u),
  hgo: @+a: Fl.Atom -> @+m: Nat -> {FlAtomRefOk(a, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(go(a, m), sg, own_h, u) == True{} : Bool},
  hrest: (@+a: Fl.Atom -> @+m: Nat -> {FlAtomRefOk(a, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(go(a, m), sg, own_h, u) == True{} : Bool}) -> {FlCodeRefOk(rest(go), sg, own_h, u) == True{} : Bool}) ->
  {FlCodeRefOk(Fa.Lit.or(x, n, go, rest), sg, own_h, u) == True{} : Bool}:
  match x hx:
    case Some{+v} hv:
      hgo(Fl.Atom.imm{v}, n, hv)
    case None{} _:
      hrest(hgo)

def lit.code.ref_ok(v: Cd0.Val, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  hgo: @+a: Fl.Atom -> @+m: Nat -> {FlAtomRefOk(a, sg, own_h, u) == True{} : Bool} -> {FlCodeRefOk(go(a, m), sg, own_h, u) == True{} : Bool}) ->
  {FlCodeRefOk(Fa.Lit.code(v, n, go), sg, own_h, u) == True{} : Bool}:
  match v:
    case Cd0.Val.lab{+k}:
      hgo(Fl.Atom.imm{Fl.Val.lab{k}}, n, {==})
    case Cd0.Val.tup{+q, +a, +b}:
      lit.or.ref_ok(Fc.Lit.number(Cd0.Val.tup{q, a, b}), n, go,
        go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)})),
        sg, own_h, u, lit.number.ref_ok(Cd0.Val.tup{q, a, b}, sg, own_h, u), hgo,
        hgo2 => lit.code.ref_ok(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), sg, own_h, u,
          +x => +n2 => hx => lit.code.ref_ok(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, sg, own_h, u,
            +y => +n3 => hy => and.i.e(FlAtomRefOk(x, sg, own_h, u) && FlAtomRefOk(y, sg, own_h, u), FlCodeRefOk(go(Fl.Atom.loc{n3}, 1n+n3), sg, own_h, u),
              K.and.i(FlAtomRefOk(x, sg, own_h, u), FlAtomRefOk(y, sg, own_h, u), hx, hy), hgo2(Fl.Atom.loc{n3}, 1n+n3, {==})))))
    case Cd0.Val.rfl{}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd0.Val.opq{}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd0.Val.fun{_, _, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd0.Val.exp{_, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd0.Val.pap{_, _, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd0.Val.nil{}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd0.Val.con{_, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})

def PapAllowed(pap: Maybe<&2, List<&2, Word(8n)>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat) -> Data:
  match pap:
    case None{}:
      Unit
    case Some{j}:
      K.P2({Nt.Home.def{s, k} == Nt.Home.def{Nt.Side.tree{}, j} : Nt.Home}, Le(4n, u))

def pap.allowed.mono(pap: Maybe<&2, List<&2, Word(8n)>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u1: Nat, +u2: Nat,
  hle: Le(u1, u2), hp: PapAllowed(pap, s, k, u1)) -> PapAllowed(pap, s, k, u2):
  match pap hp:
    case None{} _:
      Unit{}
    case Some{_} Tuple{eh, h4}:
      (eh, K.le.trans(4n, u1, u2, h4, hle))

def fn.pap.ref_ok.d(d: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +u: Nat, +sg: Nm.Trie<Nv.Sig>,
  hheq: {Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, Nt.Home.def{s, k0}) == True{} : Bool}, h4: Le(4n, u)) ->
  {FnRefOk(Fa.Fn.pap(k, d), sg, Nt.Home.def{s, k0}, u) == True{} : Bool}:
  match d:
    case False{}:
      Boo.or.l(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, Nt.Home.def{s, k0}), Nat.is_lt(1n, u)),
        Bool.and(False{}, Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))),
        K.and.i(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, Nt.Home.def{s, k0}), Nat.is_lt(1n, u), hheq, K.lt.le.lt(1n, 4n, u, {==}, h4)))
    case True{}:
      Boo.or.l(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, Nt.Home.def{s, k0}), Nat.is_lt(2n, u)),
        Bool.and(False{}, Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))),
        K.and.i(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, Nt.Home.def{s, k0}), Nat.is_lt(2n, u), hheq, K.lt.le.lt(2n, 4n, u, {==}, h4)))

def fn.pap.ref_ok(pap: Maybe<&2, List<&2, Word(8n)>>, +s: Nt.Side, +k0: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +d: Bool, +u: Nat, +sg: Nm.Trie<Nv.Sig>,
  hpap: {PapOk(pap, k) == True{} : Bool}, hall: PapAllowed(pap, s, k0, u)) ->
  {FnRefOk(Fa.Fn.pap(k, d), sg, Nt.Home.def{s, k0}, u) == True{} : Bool}:
  match pap hpap hall:
    case None{} hf _:
      K.ff({FnRefOk(Fa.Fn.pap(k, d), sg, Nt.Home.def{s, k0}, u) == True{} : Bool}, hf)
    case Some{+j} heq Tuple{eh, h4}:
      +ek : {k == j : List<&2, Word(8n)>} = Np.name.eq(k, j, heq)
      +hheq : {Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, Nt.Home.def{s, k0}) == True{} : Bool} =
        (%Equal.sym(List<&2, Word(8n)>, k, j, ek) : {Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, _}, Nt.Home.def{s, k0}) == True{} : Bool};
         %eh : {Nt.Home.is_eq(_, Nt.Home.def{s, k0}) == True{} : Bool}; home.refl(Nt.Home.def{s, k0}))
      fn.pap.ref_ok.d(d, s, k0, k, u, sg, hheq, h4)

def code.flat.ref_ok(c: Cd0.Code, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>, +pap: Maybe<&2, List<&2, Word(8n)>>,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  hc: {Cd0RefOk(c, sg, pap) == True{} : Bool},
  +hall: PapAllowed(pap, s, k0, u),
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u),
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(c, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match c hc:
    case Cd0.Code.ret{+a} ha:
      (K.le.refl(u), (env.atom.ref_ok(env, a, sg, Nt.Home.def{s, k0}, u, henv, ha), hbs))
    case Cd0.Code.lit{+v} _:
      (K.le.refl(u), (lit.code.ref_ok(v, n, a => m => Fl.Code.ret{a}, sg, Nt.Home.def{s, k0}, u, +a => +m => ha => ha), hbs))
    case Cd0.Code.eval{+a} ha:
      (K.le.refl(u), (env.atom.ref_ok(env, a, sg, Nt.Home.def{s, k0}, u, henv, ha), hbs))
    case Cd0.Code.app{_, +f, +x} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      (K.le.refl(u), (K.and.i(FlAtomRefOk(Fa.Atom.flat(env, f), sg, own_h, u), FlAtomRefOk(Fa.Atom.flat(env, x), sg, own_h, u),
        env.atom.ref_ok(env, f, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(f, sg), Cd0AtomRefOk(x, sg), h0)),
        env.atom.ref_ok(env, x, sg, own_h, u, henv, K.and.r(Cd0AtomRefOk(f, sg), Cd0AtomRefOk(x, sg), h0))), hbs))
    case Cd0.Code.apply{_, +f, +p} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      (K.le.refl(u), (K.and.i(FlAtomRefOk(Fa.Atom.flat(env, f), sg, own_h, u), FlAtomRefOk(Fa.Atom.flat(env, p), sg, own_h, u),
        env.atom.ref_ok(env, f, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(f, sg), Cd0AtomRefOk(p, sg), h0)),
        env.atom.ref_ok(env, p, sg, own_h, u, henv, K.and.r(Cd0AtomRefOk(f, sg), Cd0AtomRefOk(p, sg), h0))), hbs))
    case Cd0.Code.call{+k, +as} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +xs = Fa.Atoms.flat(env, as)
      +hxs = env.atoms.ref_ok(env, as, sg, own_h, u, henv, K.and.r(Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), Cd0AtomsRefOk(as, sg), h0))
      (K.le.refl(u), (call.code.ref_ok(Fa.Atoms.fit(Fa.Place.args(Fa.Place{own_h, ns}, k), xs), k, xs, n, sg, own_h, u,
        K.and.l(Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), Cd0AtomsRefOk(as, sg), h0),
        atoms.fit.ref_ok(Fa.Place.args(Fa.Place{own_h, ns}, k), xs, sg, own_h, u, hxs), hxs), hbs))
    case Cd0.Code.jump{+k} hrun:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      (K.le.refl(u), (K.and.i(FnRefOk(Nt.Fn.call(k), sg, own_h, u), True{},
        Boo.or.r(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k}, own_h), Nat.is_lt(0n, u)),
          Maybe.is_some(&2, Nv.Sig, Nm.Trie.get(Nv.Sig, k, sg)), sig.run.is_some(Nm.Trie.get(Nv.Sig, k, sg), hrun)), {==}), hbs))
    case Cd0.Code.push{+f, +as, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +h1 = K.and.l(Cd0RefOk(f, sg, pap) && Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), h0)
      +hf = K.and.l(Cd0RefOk(f, sg, pap), Cd0AtomsRefOk(as, sg), h1)
      +has = K.and.r(Cd0RefOk(f, sg, pap), Cd0AtomsRefOk(as, sg), h1)
      +hd = K.and.r(Cd0RefOk(f, sg, pap) && Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), h0)
      flat.push.ref_ok(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), s, k0, ns, f, d, env, n, bs, sg, u,
        caps.of.ref_ok(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}], sg, own_h, u, env.atoms.ref_ok(env, as, sg, own_h, u, henv, has), {==}),
        +as2 => +n2 => has2 => code.flat.ref_ok(f, s, k0, ns, sg, pap, Fa.Env.of(as2), n2, bs, u, hf, hall, env.with.ref_ok(as2, Lv.Levels.none(Fa.Sym), sg, own_h, u, has2, {==}), hbs),
        +bs2 => +u2 => +hle => hbs2 => code.flat.ref_ok(d, s, k0, ns, sg, pap, env, n, bs2, u2, hd, pap.allowed.mono(pap, s, k0, u, u2, hle, hall), env.ref_ok.mono(env, sg, own_h, u, u2, hle, henv), hbs2))
    case Cd0.Code.tup{+q, +a, +b, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +hab = K.and.l(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), Cd0RefOk(d, sg, pap), h0)
      +ha = env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0AtomRefOk(b, sg), hab))
      +hb = env.atom.ref_ok(env, b, sg, own_h, u, henv, K.and.r(Cd0AtomRefOk(a, sg), Cd0AtomRefOk(b, sg), hab))
      +hd = K.and.r(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), Cd0RefOk(d, sg, pap), h0)
      flat.with.ref_ok(Fa.Code.flat(d, Fa.Place{own_h, ns}, Fa.Env.level(env, n), 1n+n, bs, u),
        c2 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, c2}, sg, own_h, u,
        code.flat.ref_ok(d, s, k0, ns, sg, pap, Fa.Env.level(env, n), 1n+n, bs, u, hd, hall,
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, Fa.Sym.atom{Fl.Atom.loc{n}}, {==}, henv), hbs),
        +c2 => +u2 => +hle => hc2 => K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2) && FlAtomRefOk(Fa.Atom.flat(env, b), sg, own_h, u2), FlCodeRefOk(c2, sg, own_h, u2),
          K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2), FlAtomRefOk(Fa.Atom.flat(env, b), sg, own_h, u2),
            fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha), fl.atom.ref_ok.mono(Fa.Atom.flat(env, b), sg, own_h, u, u2, hle, hb)), hc2))
    case Cd0.Code.con{+a, +b, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +hab = K.and.l(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), Cd0RefOk(d, sg, pap), h0)
      +hsa = env.sym.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0AtomRefOk(b, sg), hab))
      +hsb = env.sym.ref_ok(env, b, sg, own_h, u, henv, K.and.r(Cd0AtomRefOk(a, sg), Cd0AtomRefOk(b, sg), hab))
      +ha = sym.at.ref_ok(Fa.Env.sym(env, a), sg, own_h, u, hsa)
      +hb = sym.at.ref_ok(Fa.Env.sym(env, b), sg, own_h, u, hsb)
      +hd = K.and.r(Cd0AtomRefOk(a, sg) && Cd0AtomRefOk(b, sg), Cd0RefOk(d, sg, pap), h0)
      +env2 = Fa.Env.push(env, Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)})
      flat.with.ref_ok(Fa.Code.flat(d, Fa.Place{own_h, ns}, env2, 1n+n, bs, u),
        c2 => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, c2}, sg, own_h, u,
        code.flat.ref_ok(d, s, k0, ns, sg, pap, env2, 1n+n, bs, u, hd, hall,
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)},
            K.and.i(SymRefOk(Fa.Env.sym(env, a), sg, own_h, u), SymRefOk(Fa.Env.sym(env, b), sg, own_h, u), hsa, hsb), henv), hbs),
        +c2 => +u2 => +hle => hc2 => K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2) && FlAtomRefOk(Fa.Atom.flat(env, b), sg, own_h, u2), FlCodeRefOk(c2, sg, own_h, u2),
          K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2), FlAtomRefOk(Fa.Atom.flat(env, b), sg, own_h, u2),
            fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha), fl.atom.ref_ok.mono(Fa.Atom.flat(env, b), sg, own_h, u, u2, hle, hb)), hc2))
    case Cd0.Code.clo{+dl, +f, +as, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +h1 = K.and.l(Cd0RefOk(f, sg, pap) && Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), h0)
      +hf = K.and.l(Cd0RefOk(f, sg, pap), Cd0AtomsRefOk(as, sg), h1)
      +has = K.and.r(Cd0RefOk(f, sg, pap), Cd0AtomsRefOk(as, sg), h1)
      +hd = K.and.r(Cd0RefOk(f, sg, pap) && Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), h0)
      flat.clo.ref_ok(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), s, k0, ns, dl, n, f, d, env, bs, sg, u,
        caps.of.ref_ok(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}], sg, own_h, u, env.atoms.ref_ok(env, as, sg, own_h, u, henv, has), {==}),
        +as2 => +n2 => has2 => code.flat.ref_ok(f, s, k0, ns, sg, pap, Fa.Env.of(as2), n2, bs, u, hf, hall, env.with.ref_ok(as2, Lv.Levels.none(Fa.Sym), sg, own_h, u, has2, {==}), hbs),
        +bs2 => +u2 => +a => +n2 => +hle => hbs2 => ha => code.flat.ref_ok(d, s, k0, ns, sg, pap, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, hd, pap.allowed.mono(pap, s, k0, u, u2, hle, hall),
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u2) == True{} : Bool}, env, Fa.Sym.atom{a}, ha, env.ref_ok.mono(env, sg, own_h, u, u2, hle, henv)), hbs2))
    case Cd0.Code.exp{+f, +as, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +h1 = K.and.l(Cd0RefOk(f, sg, pap) && Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), h0)
      +hf = K.and.l(Cd0RefOk(f, sg, pap), Cd0AtomsRefOk(as, sg), h1)
      +has = K.and.r(Cd0RefOk(f, sg, pap), Cd0AtomsRefOk(as, sg), h1)
      +hd = K.and.r(Cd0RefOk(f, sg, pap) && Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), h0)
      flat.exp.ref_ok(Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{}), s, k0, ns, n, f, d, env, bs, sg, u,
        caps.of.ref_ok(Fa.Atoms.flat(env, as), 0n, Nil{}, sg, own_h, u, env.atoms.ref_ok(env, as, sg, own_h, u, henv, has), {==}),
        +as2 => +n2 => has2 => code.flat.ref_ok(f, s, k0, ns, sg, pap, Fa.Env.of(as2), n2, bs, u, hf, hall, env.with.ref_ok(as2, Lv.Levels.none(Fa.Sym), sg, own_h, u, has2, {==}), hbs),
        +bs2 => +u2 => +a => +n2 => +hle => hbs2 => ha => code.flat.ref_ok(d, s, k0, ns, sg, pap, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, hd, pap.allowed.mono(pap, s, k0, u, u2, hle, hall),
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u2) == True{} : Bool}, env, Fa.Sym.atom{a}, ha, env.ref_ok.mono(env, sg, own_h, u, u2, hle, henv)), hbs2))
    case Cd0.Code.pap{+k, +dl, +a, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +h1 = K.and.l(PapOk(pap, k) && Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0)
      +hpap = fn.pap.ref_ok(pap, s, k0, k, dl, u, sg, K.and.l(PapOk(pap, k), Cd0AtomRefOk(a, sg), h1), hall)
      +ha = env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.r(PapOk(pap, k), Cd0AtomRefOk(a, sg), h1))
      +hd = K.and.r(PapOk(pap, k) && Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0)
      flat.with.ref_ok(Fa.Code.flat(d, Fa.Place{own_h, ns}, Fa.Env.level(env, n), 1n+n, bs, u),
        c2 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, dl), [Fa.Atom.flat(env, a)]}, c2}, sg, own_h, u,
        code.flat.ref_ok(d, s, k0, ns, sg, pap, Fa.Env.level(env, n), 1n+n, bs, u, hd, hall,
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, Fa.Sym.atom{Fl.Atom.loc{n}}, {==}, henv), hbs),
        +c2 => +u2 => +hle => hc2 => K.and.i(FnRefOk(Fa.Fn.pap(k, dl), sg, own_h, u2) && (FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2) && True{}), FlCodeRefOk(c2, sg, own_h, u2),
          K.and.i(FnRefOk(Fa.Fn.pap(k, dl), sg, own_h, u2), FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2) && True{},
            fn.ref_ok.mono(Fa.Fn.pap(k, dl), sg, own_h, u, u2, hle, hpap),
            K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2), True{}, fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha), {==})), hc2))
    case Cd0.Code.more{+a, +ch, +cm} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +h1 = K.and.l(Cd0AtomRefOk(a, sg) && Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), h0)
      +ha = env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, pap), h1))
      +hh = K.and.r(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, pap), h1)
      +hm = K.and.r(Cd0AtomRefOk(a, sg) && Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), h0)
      +rh = Fa.Code.flat(ch, Fa.Place{own_h, ns}, env, n, bs, u)
      +hrh = code.flat.ref_ok(ch, s, k0, ns, sg, pap, env, n, bs, u, hh, hall, henv, hbs)
      Fk.more.any(r => FlatRefOk(r, sg, own_h, u), Fa.Env.sym(env, a), z => rh, z => Fa.Code.flat(cm, Fa.Place{own_h, ns}, env, n, bs, u),
        z => Fa.Flat.or(rh, bs2 => u2 => Fa.Code.flat(cm, Fa.Place{own_h, ns}, env, n, bs2, u2), c1 => c2 => Fl.Code.more{Fa.Atom.flat(env, a), c1, c2}),
        hrh, code.flat.ref_ok(cm, s, k0, ns, sg, pap, env, n, bs, u, hm, hall, henv, hbs),
        flat.or.ref_ok(rh, bs2 => u2 => Fa.Code.flat(cm, Fa.Place{own_h, ns}, env, n, bs2, u2), c1 => c2 => Fl.Code.more{Fa.Atom.flat(env, a), c1, c2}, sg, own_h, u, hrh,
          +bs2 => +u2 => +hle => hbs2 => code.flat.ref_ok(cm, s, k0, ns, sg, pap, env, n, bs2, u2, hm, pap.allowed.mono(pap, s, k0, u, u2, hle, hall), env.ref_ok.mono(env, sg, own_h, u, u2, hle, henv), hbs2),
          +u2 => +c1 => +c2 => hle => hc1 => hc2 => K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2) && FlCodeRefOk(c1, sg, own_h, u2), FlCodeRefOk(c2, sg, own_h, u2),
            K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2), FlCodeRefOk(c1, sg, own_h, u2), fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha), hc1), hc2)))
    case Cd0.Code.open{+a, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +hd = K.and.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0)
      flat.open.ref_ok(Fa.Env.sym(env, a), n, s1 => s2 => n2 => Fa.Code.flat(d, Fa.Place{own_h, ns}, Fa.Env.push(Fa.Env.push(env, s1), s2), n2, bs, u), sg, own_h, u,
        env.sym.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0)),
        +s1 => +s2 => +n2 => hs1 => hs2 => code.flat.ref_ok(d, s, k0, ns, sg, pap, Fa.Env.push(Fa.Env.push(env, s1), s2), n2, bs, u, hd, hall,
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, Fa.Env.push(env, s1), s2, hs2,
            La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, s1, hs1, henv)), hbs))
    case Cd0.Code.split{+q, +a, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +ha = env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0))
      +hd = K.and.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0)
      +r = Fa.Code.flat(d, Fa.Place{own_h, ns}, Fa.Env.levels(2n, n, env), 2n+n, bs, u)
      Fk.apart.any(z => FlatRefOk(z, sg, own_h, u), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2)),
        (K.le.refl(u), ({==}, hbs)),
        flat.with.ref_ok(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2), sg, own_h, u,
          code.flat.ref_ok(d, s, k0, ns, sg, pap, Fa.Env.levels(2n, n, env), 2n+n, bs, u, hd, hall, env.levels.ref_ok(2n, n, env, sg, own_h, u, henv), hbs),
          +d2 => +u2 => hle => hd2 => split.code.if.ref_ok(Fa.Code.needs_pair(d2, n, 8n), q, Fa.Atom.flat(env, a), d2, sg, own_h, u2, fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha), hd2)))
    case Cd0.Code.unpair{+a, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +ha = env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0))
      +hd = K.and.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0)
      +r = Fa.Code.flat(d, Fa.Place{own_h, ns}, Fa.Env.levels(3n, n, env), 3n+n, bs, u)
      Fk.apart.any(z => FlatRefOk(z, sg, own_h, u), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}),
        (K.le.refl(u), ({==}, hbs)),
        flat.with.ref_ok(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}, sg, own_h, u,
          code.flat.ref_ok(d, s, k0, ns, sg, pap, Fa.Env.levels(3n, n, env), 3n+n, bs, u, hd, hall, env.levels.ref_ok(3n, n, env, sg, own_h, u, henv), hbs),
          +d2 => +u2 => hle => hd2 => K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2), FlCodeRefOk(d2, sg, own_h, u2), fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha), hd2)))
    case Cd0.Code.data{+a, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +ha = env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0))
      +hd = K.and.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0)
      +r = Fa.Code.flat(d, Fa.Place{own_h, ns}, env, n, bs, u)
      +hr = code.flat.ref_ok(d, s, k0, ns, sg, pap, env, n, bs, u, hd, hall, henv, hbs)
      Fk.test.any(z => FlatRefOk(z, sg, own_h, u), Fa.Atom.flat(env, a), v => Fl.Val.is_data(v), bs, u, z => r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2},
        (K.le.refl(u), ({==}, hbs)), hr,
        flat.with.ref_ok(r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2}, sg, own_h, u, hr,
          +d2 => +u2 => hle => hd2 => K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2), FlCodeRefOk(d2, sg, own_h, u2), fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha), hd2)))
    case Cd0.Code.rfl{+a, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +ha = env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0))
      +hd = K.and.r(Cd0AtomRefOk(a, sg), Cd0RefOk(d, sg, pap), h0)
      +r = Fa.Code.flat(d, Fa.Place{own_h, ns}, env, n, bs, u)
      +hr = code.flat.ref_ok(d, s, k0, ns, sg, pap, env, n, bs, u, hd, hall, henv, hbs)
      Fk.test.any(z => FlatRefOk(z, sg, own_h, u), Fa.Atom.flat(env, a), v => Fa.Val.is_rfl(v), bs, u, z => r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2},
        (K.le.refl(u), ({==}, hbs)), hr,
        flat.with.ref_ok(r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2}, sg, own_h, u, hr,
          +d2 => +u2 => hle => hd2 => K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2), FlCodeRefOk(d2, sg, own_h, u2), fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha), hd2)))
    case Cd0.Code.mat{+a, +k, +ch, +cm} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +h1 = K.and.l(Cd0AtomRefOk(a, sg) && Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), h0)
      +ha = env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, pap), h1))
      +hh = K.and.r(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, pap), h1)
      +hm = K.and.r(Cd0AtomRefOk(a, sg) && Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), h0)
      +rh = Fa.Code.flat(ch, Fa.Place{own_h, ns}, env, n, bs, u)
      +hrh = code.flat.ref_ok(ch, s, k0, ns, sg, pap, env, n, bs, u, hh, hall, henv, hbs)
      Fk.mat.any(z => FlatRefOk(z, sg, own_h, u), Fa.Atom.flat(env, a), k, bs, u, z => rh, z => Fa.Code.flat(cm, Fa.Place{own_h, ns}, env, n, bs, u),
        z => Fa.Flat.or(rh, bs2 => u2 => Fa.Code.flat(cm, Fa.Place{own_h, ns}, env, n, bs2, u2), c1 => c2 => Fl.Code.mat{Fa.Atom.flat(env, a), k, c1, c2}),
        (K.le.refl(u), ({==}, hbs)), hrh, code.flat.ref_ok(cm, s, k0, ns, sg, pap, env, n, bs, u, hm, hall, henv, hbs),
        flat.or.ref_ok(rh, bs2 => u2 => Fa.Code.flat(cm, Fa.Place{own_h, ns}, env, n, bs2, u2), c1 => c2 => Fl.Code.mat{Fa.Atom.flat(env, a), k, c1, c2}, sg, own_h, u, hrh,
          +bs2 => +u2 => +hle => hbs2 => code.flat.ref_ok(cm, s, k0, ns, sg, pap, env, n, bs2, u2, hm, pap.allowed.mono(pap, s, k0, u, u2, hle, hall), env.ref_ok.mono(env, sg, own_h, u, u2, hle, henv), hbs2),
          +u2 => +c1 => +c2 => hle => hc1 => hc2 => K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2) && FlCodeRefOk(c1, sg, own_h, u2), FlCodeRefOk(c2, sg, own_h, u2),
            K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2), FlCodeRefOk(c1, sg, own_h, u2), fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha), hc1), hc2)))
    case Cd0.Code.case{+a, +k, +l, +ch, +cm} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +h1 = K.and.l(Cd0AtomRefOk(a, sg) && Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), h0)
      +ha = env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, pap), h1))
      +hh = K.and.r(Cd0AtomRefOk(a, sg), Cd0RefOk(ch, sg, pap), h1)
      +hm = K.and.r(Cd0AtomRefOk(a, sg) && Cd0RefOk(ch, sg, pap), Cd0RefOk(cm, sg, pap), h0)
      +rh = Fa.Code.flat(ch, Fa.Place{own_h, ns}, Fa.Env.levels(l, 1n+n, env), Nat.add(l, 1n+n), bs, u)
      Fk.apart.any(z => FlatRefOk(z, sg, own_h, u), Fa.Atom.flat(env, a), bs, u,
        z => Fa.Flat.or(rh, bs2 => u2 => Fa.Code.flat(cm, Fa.Place{own_h, ns}, env, 1n+n, bs2, u2),
          c1 => c2 => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, k, l, c1, Fl.Code.stuck{}, c2}}),
        (K.le.refl(u), ({==}, hbs)),
        flat.or.ref_ok(rh, bs2 => u2 => Fa.Code.flat(cm, Fa.Place{own_h, ns}, env, 1n+n, bs2, u2),
          c1 => c2 => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, k, l, c1, Fl.Code.stuck{}, c2}}, sg, own_h, u,
          code.flat.ref_ok(ch, s, k0, ns, sg, pap, Fa.Env.levels(l, 1n+n, env), Nat.add(l, 1n+n), bs, u, hh, hall, env.levels.ref_ok(l, 1n+n, env, sg, own_h, u, henv), hbs),
          +bs2 => +u2 => +hle => hbs2 => code.flat.ref_ok(cm, s, k0, ns, sg, pap, env, 1n+n, bs2, u2, hm, pap.allowed.mono(pap, s, k0, u, u2, hle, hall), env.ref_ok.mono(env, sg, own_h, u, u2, hle, henv), hbs2),
          +u2 => +c1 => +c2 => hle => hc1 => hc2 => K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2),
            FlCodeRefOk(Fl.Code.arm{Fl.Atom.loc{n}, k, l, c1, Fl.Code.stuck{}, c2}, sg, own_h, u2),
            fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u, u2, hle, ha),
            K.and.i(FlCodeRefOk(c1, sg, own_h, u2) && True{}, FlCodeRefOk(c2, sg, own_h, u2),
              K.and.i(FlCodeRefOk(c1, sg, own_h, u2), True{}, hc1, {==}), hc2))))
    case Cd0.Code.min{+a, +b} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      (K.le.refl(u), (K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u), FlAtomRefOk(Fa.Atom.flat(env, b), sg, own_h, u),
        env.atom.ref_ok(env, a, sg, own_h, u, henv, K.and.l(Cd0AtomRefOk(a, sg), Cd0AtomRefOk(b, sg), h0)),
        env.atom.ref_ok(env, b, sg, own_h, u, henv, K.and.r(Cd0AtomRefOk(a, sg), Cd0AtomRefOk(b, sg), h0))), hbs))
    case Cd0.Code.cut{+as, +d} +h0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      code.flat.ref_ok(d, s, k0, ns, sg, pap, Fa.Env.cut(as, env, Lv.Levels.none(Fa.Sym)), n, bs, u,
        K.and.r(Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), h0), hall,
        env.cut.ref_ok(as, env, Lv.Levels.none(Fa.Sym), sg, own_h, u, henv, {==}, K.and.l(Cd0AtomsRefOk(as, sg), Cd0RefOk(d, sg, pap), h0)), hbs)
    case Cd0.Code.stuck{} _:
      (K.le.refl(u), ({==}, hbs))


# Part 6b.4b: Def.run no-pap (run.term.ref_ok), def.blocks.ref_ok, and source.lack
# --------------------------------------------------------------------------------

def EnvLen(env: Fa.Env()) -> Nat:
  match env:
    case Lv.Levels{n, _}:
      n

def EnvAt(env: Fa.Env(), i: Nat) -> Fa.Sym:
  Lv.Levels.at(Fa.Sym, env, i, Fa.Sym.imm(Fl.Val.nil{}))

def nat.sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def nat.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def lt.add.sub(i: Nat, n: Nat, hlt: {Nat.is_lt(i, n) == True{} : Bool}) ->
  {1n+Nat.add(i, Nat.sub(n, 1n+i)) == n : Nat}:
  match i n hlt:
    case 0n 0n hf:
      K.ff({1n == 0n : Nat}, hf)
    case 1n+(+p) 0n hf:
      K.ff({1n+Nat.add(1n+p, Nat.sub(0n, 2n+p)) == 0n : Nat}, hf)
    case 0n 1n+(+q) _:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(q, 0n), q, nat.sub.zero(q))
    case 1n+(+p) 1n+(+q) h0:
      Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(p, Nat.sub(q, 1n+p)), q, lt.add.sub(p, q, h0))

def env.at.push(env: Fa.Env(), +x: Fa.Sym) ->
  {EnvAt(Fa.Env.push(env, x), EnvLen(env)) == x : Fa.Sym}:
  match env:
    case Lv.Levels{+n, +ts}:
      %K.add.zero(n) : {Lv.Levels.at(Fa.Sym, Lv.Levels.push(Fa.Sym, Lv.Levels{n, ts}, x), _, Fa.Sym.imm(Fl.Val.nil{})) == x : Fa.Sym}
      L.pushes.at(Fa.Sym, [x], n, ts, 0n, Fa.Sym.imm(Fl.Val.nil{}))

def env.at.old.go(+ts: Lv.Trees<Fa.Sym>, +x: Fa.Sym, +i: Nat, +m: Nat) ->
  {EnvAt(Fa.Env.push(Lv.Levels{1n+Nat.add(i, m), ts}, x), i) == EnvAt(Lv.Levels{1n+Nat.add(i, m), ts}, i) : Fa.Sym}:
  Equal.trans(Fa.Sym,
    EnvAt(Fa.Env.push(Lv.Levels{1n+Nat.add(i, m), ts}, x), i),
    Lv.Trees.at(Fa.Sym, ts, m, Fa.Sym.imm(Fl.Val.nil{})),
    EnvAt(Lv.Levels{1n+Nat.add(i, m), ts}, i),
    L.pushes.old(Fa.Sym, [x], ts, i, m, Fa.Sym.imm(Fl.Val.nil{})),
    Equal.sym(Fa.Sym, EnvAt(Lv.Levels{1n+Nat.add(i, m), ts}, i), Lv.Trees.at(Fa.Sym, ts, m, Fa.Sym.imm(Fl.Val.nil{})),
      L.pushes.old(Fa.Sym, Nil{}, ts, i, m, Fa.Sym.imm(Fl.Val.nil{}))))

def env.at.old(env: Fa.Env(), +x: Fa.Sym, +i: Nat, hlt: {Nat.is_lt(i, EnvLen(env)) == True{} : Bool}) ->
  {EnvAt(Fa.Env.push(env, x), i) == EnvAt(env, i) : Fa.Sym}:
  match env hlt:
    case Lv.Levels{+n, +ts} hl0:
      +m = Nat.sub(n, 1n+i)
      %lt.add.sub(i, n, hl0) : {EnvAt(Fa.Env.push(Lv.Levels{_, ts}, x), i) == EnvAt(Lv.Levels{_, ts}, i) : Fa.Sym}
      env.at.old.go(ts, x, i, m)

def env.len.push(env: Fa.Env(), +x: Fa.Sym) -> {EnvLen(Fa.Env.push(env, x)) == 1n+EnvLen(env) : Nat}:
  match env:
    case Lv.Levels{_, _}:
      {==}

def env.at.push2.fst(+env: Fa.Env(), +a: Fa.Sym, +b: Fa.Sym) ->
  {EnvAt(Fa.Env.push(Fa.Env.push(env, a), b), EnvLen(env)) == a : Fa.Sym}:
  +e1 : {EnvLen(Fa.Env.push(env, a)) == 1n+EnvLen(env) : Nat} = env.len.push(env, a)
  +hlt : {Nat.is_lt(EnvLen(env), EnvLen(Fa.Env.push(env, a))) == True{} : Bool} =
    (%Equal.sym(Nat, EnvLen(Fa.Env.push(env, a)), 1n+EnvLen(env), e1) : {Nat.is_lt(EnvLen(env), _) == True{} : Bool};
     K.le.lt(EnvLen(env), 1n+EnvLen(env), K.le.refl(1n+EnvLen(env))))
  Equal.trans(Fa.Sym,
    EnvAt(Fa.Env.push(Fa.Env.push(env, a), b), EnvLen(env)),
    EnvAt(Fa.Env.push(env, a), EnvLen(env)), a,
    env.at.old(Fa.Env.push(env, a), b, EnvLen(env), hlt),
    env.at.push(env, a))

def env.at.push2.snd(+env: Fa.Env(), +a: Fa.Sym, +b: Fa.Sym) ->
  {EnvAt(Fa.Env.push(Fa.Env.push(env, a), b), 1n+EnvLen(env)) == b : Fa.Sym}:
  %env.len.push(env, a) : {EnvAt(Fa.Env.push(Fa.Env.push(env, a), b), _) == b : Fa.Sym}
  env.at.push(Fa.Env.push(env, a), b)

def env.at.push2.old(+env: Fa.Env(), +a: Fa.Sym, +b: Fa.Sym, +i: Nat, +hlt: {Nat.is_lt(i, EnvLen(env)) == True{} : Bool}) ->
  {EnvAt(Fa.Env.push(Fa.Env.push(env, a), b), i) == EnvAt(env, i) : Fa.Sym}:
  +e1 : {EnvLen(Fa.Env.push(env, a)) == 1n+EnvLen(env) : Nat} = env.len.push(env, a)
  +hlt2 : {Nat.is_lt(i, EnvLen(Fa.Env.push(env, a))) == True{} : Bool} =
    (%Equal.sym(Nat, EnvLen(Fa.Env.push(env, a)), 1n+EnvLen(env), e1) : {Nat.is_lt(i, _) == True{} : Bool};
     K.lt.le.lt(i, EnvLen(env), 1n+EnvLen(env), hlt, K.le.succ(EnvLen(env), EnvLen(env), K.le.refl(EnvLen(env)))))
  Equal.trans(Fa.Sym,
    EnvAt(Fa.Env.push(Fa.Env.push(env, a), b), i),
    EnvAt(Fa.Env.push(env, a), i), EnvAt(env, i),
    env.at.old(Fa.Env.push(env, a), b, i, hlt2),
    env.at.old(env, a, i, hlt))

# Who.Code.with commutation helpers
# ---------------------------------

def code.with.open(fd: Bool, +a: Cd0.Atom, +c: Cd0.Code) ->
  {Who.Code.with(fd, Cd0.Code.open{a, c}) == Cd0.Code.open{a, Who.Code.with(fd, c)} : Cd0.Code}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def code.with.con(fd: Bool, +a: Cd0.Atom, +b: Cd0.Atom, +c: Cd0.Code) ->
  {Who.Code.with(fd, Cd0.Code.con{a, b, c}) == Cd0.Code.con{a, b, Who.Code.with(fd, c)} : Cd0.Code}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def code.with.split(fd: Bool, +q: Bool, +a: Cd0.Atom, +c: Cd0.Code) ->
  {Who.Code.with(fd, Cd0.Code.split{q, a, c}) == Cd0.Code.split{q, a, Who.Code.with(fd, c)} : Cd0.Code}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def code.with.unpair(fd: Bool, +a: Cd0.Atom, +c: Cd0.Code) ->
  {Who.Code.with(fd, Cd0.Code.unpair{a, c}) == Cd0.Code.unpair{a, Who.Code.with(fd, c)} : Cd0.Code}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def code.with.data(fd: Bool, +a: Cd0.Atom, +c: Cd0.Code) ->
  {Who.Code.with(fd, Cd0.Code.data{a, c}) == Cd0.Code.data{a, Who.Code.with(fd, c)} : Cd0.Code}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def code.with.mat(fd: Bool, +a: Cd0.Atom, +k: List<&2, Word(8n)>, +h: Cd0.Code, +m: Cd0.Code) ->
  {Who.Code.with(fd, Cd0.Code.mat{a, k, h, m}) == Cd0.Code.mat{a, k, Who.Code.with(fd, h), Who.Code.with(fd, m)} : Cd0.Code}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def code.with.case(fd: Bool, +a: Cd0.Atom, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd0.Code, +m: Cd0.Code) ->
  {Who.Code.with(fd, Cd0.Code.case{a, k, r, h, m}) == Cd0.Code.case{a, k, r, Who.Code.with(fd, h), Who.Code.with(fd, m)} : Cd0.Code}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def code.with.cut(fd: Bool, +as: List<&2, Cd0.Atom>, +c: Cd0.Code) ->
  {Who.Code.with(fd, Cd0.Code.cut{as, c}) == Cd0.Code.cut{as, Who.Code.with(fd, c)} : Cd0.Code}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def code.with.stuck(fd: Bool) -> {Who.Code.with(fd, Cd0.Code.stuck{}) == Cd0.Code.stuck{} : Cd0.Code}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def code.with.ops(+fd: Bool, ops: List<&2, Nv.Op>, +c: Cd0.Code) ->
  {Who.Code.with(fd, Nv.Ops.code(ops, c)) == Nv.Ops.code(ops, Who.Code.with(fd, c)) : Cd0.Code}:
  match ops:
    case Nil{}:
      {==}
    case Con{Nv.Op.open{+a}, +rest}:
      Equal.trans(Cd0.Code,
        Who.Code.with(fd, Nv.Ops.code(rest, Cd0.Code.open{a, c})),
        Nv.Ops.code(rest, Who.Code.with(fd, Cd0.Code.open{a, c})),
        Nv.Ops.code(rest, Cd0.Code.open{a, Who.Code.with(fd, c)}),
        code.with.ops(fd, rest, Cd0.Code.open{a, c}),
        Equal.cong(Cd0.Code, Cd0.Code, z => Nv.Ops.code(rest, z), Who.Code.with(fd, Cd0.Code.open{a, c}), Cd0.Code.open{a, Who.Code.with(fd, c)}, code.with.open(fd, a, c)))
    case Con{Nv.Op.con{+a, +b}, +rest}:
      Equal.trans(Cd0.Code,
        Who.Code.with(fd, Nv.Ops.code(rest, Cd0.Code.con{a, b, c})),
        Nv.Ops.code(rest, Who.Code.with(fd, Cd0.Code.con{a, b, c})),
        Nv.Ops.code(rest, Cd0.Code.con{a, b, Who.Code.with(fd, c)}),
        code.with.ops(fd, rest, Cd0.Code.con{a, b, c}),
        Equal.cong(Cd0.Code, Cd0.Code, z => Nv.Ops.code(rest, z), Who.Code.with(fd, Cd0.Code.con{a, b, c}), Cd0.Code.con{a, b, Who.Code.with(fd, c)}, code.with.con(fd, a, b, c)))
    case Con{Nv.Op.unpair{+a}, +rest}:
      Equal.trans(Cd0.Code,
        Who.Code.with(fd, Nv.Ops.code(rest, Cd0.Code.unpair{a, c})),
        Nv.Ops.code(rest, Who.Code.with(fd, Cd0.Code.unpair{a, c})),
        Nv.Ops.code(rest, Cd0.Code.unpair{a, Who.Code.with(fd, c)}),
        code.with.ops(fd, rest, Cd0.Code.unpair{a, c}),
        Equal.cong(Cd0.Code, Cd0.Code, z => Nv.Ops.code(rest, z), Who.Code.with(fd, Cd0.Code.unpair{a, c}), Cd0.Code.unpair{a, Who.Code.with(fd, c)}, code.with.unpair(fd, a, c)))

# BadSym and Pend.two stuck theorem (term.two_bad.ref_ok)
# ------------------------------------------------------

def BadSym() -> Fa.Sym:
  Fa.Sym.imm(Fl.Val.exp{Fl.Rt.stuck(), Fl.Val.nil{}})

def flat.open.stuck(s: Fa.Sym, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  -body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat,
  hbody: @+x: Fa.Sym -> @+y: Fa.Sym -> @+n2: Nat -> {body(x, y, n2) == Fa.Flat.stuck(bs, u) : Fa.Flat}) ->
  {Fa.Flat.open(s, n, body) == Fa.Flat.stuck(bs, u) : Fa.Flat}:
  match s:
    case Fa.Sym.list{_, +x, +y}:
      hbody(x, y, n)
    case Fa.Sym.atom{+a}:
      %Equal.sym(Fa.Flat, body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), Fa.Flat.stuck(bs, u),
        hbody(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n)) :
        {Fa.Flat.with(_, d => Fl.Code.open{a, d}) == Fa.Flat.stuck(bs, u) : Fa.Flat}
      {==}

def two_bad.p_unpair(+fd: Bool, +o: Fa.Place, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +m: Nat, +i_p: Nat, +p_rest: Fa.Sym, +c2: Cd0.Code,
  elen: {EnvLen(env) == m : Nat},
  ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym}) ->
  {Fa.Code.flat(Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m}, c2}}, o, env, n, bs, u) == Fa.Flat.stuck(bs, u) : Fa.Flat}:
  %Equal.sym(Fa.Sym, EnvAt(env, 1n), Fa.Sym.list{i_p, BadSym(), p_rest}, ep) :
    {Fa.Flat.open(_, n, x => y => n2 => Fa.Code.flat(Cd0.Code.unpair{Cd0.Atom.loc{m}, c2}, o, Fa.Env.push(Fa.Env.push(env, x), y), n2, bs, u)) == Fa.Flat.stuck(bs, u) : Fa.Flat}
  +e3 : {EnvAt(Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), m) == BadSym() : Fa.Sym} =
    (%elen : {EnvAt(Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), _) == BadSym() : Fa.Sym};
     env.at.push2.fst(env, BadSym(), p_rest))
  %Equal.sym(Fa.Sym, EnvAt(Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), m), BadSym(), e3) :
    {Fa.Flat.apart(Fa.Sym.at(_), bs, u, z => Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(3n, n, Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest)), 3n+n, bs, u), d => Fl.Code.unpair{Fa.Sym.at(_), d})) == Fa.Flat.stuck(bs, u) : Fa.Flat}
  {==}

def two_bad.p_split(+fd: Bool, +q: Bool, +o: Fa.Place, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +i_p: Nat, +p_rest: Fa.Sym, +c2: Cd0.Code,
  elen: {EnvLen(env) == 3n : Nat},
  ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym}) ->
  {Fa.Code.flat(Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{q, Cd0.Atom.loc{3n}, c2}}, o, env, n, bs, u) == Fa.Flat.stuck(bs, u) : Fa.Flat}:
  %Equal.sym(Fa.Sym, EnvAt(env, 1n), Fa.Sym.list{i_p, BadSym(), p_rest}, ep) :
    {Fa.Flat.open(_, n, x => y => n2 => Fa.Code.flat(Cd0.Code.split{q, Cd0.Atom.loc{3n}, c2}, o, Fa.Env.push(Fa.Env.push(env, x), y), n2, bs, u)) == Fa.Flat.stuck(bs, u) : Fa.Flat}
  +e3 : {EnvAt(Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), 3n) == BadSym() : Fa.Sym} =
    (%elen : {EnvAt(Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), _) == BadSym() : Fa.Sym};
     env.at.push2.fst(env, BadSym(), p_rest))
  %Equal.sym(Fa.Sym, EnvAt(Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), 3n), BadSym(), e3) :
    {Fa.Flat.apart(Fa.Sym.at(_), bs, u, z => Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(2n, n, Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest)), 2n+n, bs, u), d => Fa.Split.code(q, Fa.Sym.at(_), n, d))) == Fa.Flat.stuck(bs, u) : Fa.Flat}
  {==}

def two_bad.p_case(+k: List<&2, Word(8n)>, +r: Nat, +o: Fa.Place, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +i_p: Nat, +p_rest: Fa.Sym, +ch: Cd0.Code, +cm: Cd0.Code,
  elen: {EnvLen(env) == 3n : Nat},
  ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym}) ->
  {Fa.Code.flat(Cd0.Code.open{Nv.Atom.p(), Cd0.Code.case{Cd0.Atom.loc{3n}, k, r, ch, cm}}, o, env, n, bs, u) == Fa.Flat.stuck(bs, u) : Fa.Flat}:
  %Equal.sym(Fa.Sym, EnvAt(env, 1n), Fa.Sym.list{i_p, BadSym(), p_rest}, ep) :
    {Fa.Flat.open(_, n, x => y => n2 => Fa.Code.flat(Cd0.Code.case{Cd0.Atom.loc{3n}, k, r, ch, cm}, o, Fa.Env.push(Fa.Env.push(env, x), y), n2, bs, u)) == Fa.Flat.stuck(bs, u) : Fa.Flat}
  +e3 : {EnvAt(Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), 3n) == BadSym() : Fa.Sym} =
    (%elen : {EnvAt(Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), _) == BadSym() : Fa.Sym};
     env.at.push2.fst(env, BadSym(), p_rest))
  %Equal.sym(Fa.Sym, EnvAt(Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), 3n), BadSym(), e3) :
    {Fa.Flat.apart(Fa.Sym.at(_), bs, u, z => Fa.Flat.or(Fa.Code.flat(ch, o, Fa.Env.levels(r, 1n+n, Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest)), Nat.add(r, 1n+n), bs, u), bs2 => u2 => Fa.Code.flat(cm, o, Fa.Env.push(Fa.Env.push(env, BadSym()), p_rest), 1n+n, bs2, u2), c1 => c2 => Fl.Code.norm{Fa.Sym.at(_), Fl.Code.arm{Fl.Atom.loc{n}, k, r, c1, Fl.Code.stuck{}, c2}})) == Fa.Flat.stuck(bs, u) : Fa.Flat}
  {==}

def two_bad.entry_open(p: Nat, +e_atom: Cd0.Atom, +m: Nat, +ops: List<&2, Nv.Op>,
  +o: Fa.Place, +env0: Fa.Env(), +n0: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +i_p: Nat, +p_rest: Fa.Sym, -mk: Nv.Ops -> Cd0.Code,
  hmk: @+ops2: List<&2, Nv.Op> -> @+x2: Cd0.Atom -> @+m2: Nat -> @-P: Type ->
    (@+tail: Cd0.Code -> {mk(Nv.Ops{ops2, x2, m2}) == Nv.Ops.code(ops2, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail}}) : Cd0.Code} -> P) -> P,
  +hm3: Le(3n, m),
  hops: @+c: Cd0.Code ->
    (@+env: Fa.Env() -> @+n: Nat -> {EnvLen(env) == m : Nat} -> {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym} ->
      {Fa.Code.flat(c, o, env, n, bs, u) == Fa.Flat.stuck(bs, u) : Fa.Flat}) ->
    {Fa.Code.flat(Nv.Ops.code(ops, c), o, env0, n0, bs, u) == Fa.Flat.stuck(bs, u) : Fa.Flat}) ->
  {Fa.Code.flat(mk(Nv.Ops.entry(p, e_atom, m, ops)), o, env0, n0, bs, u) == Fa.Flat.stuck(bs, u) : Fa.Flat}:
  match p:
    case 0n:
      hmk(Con{Nv.Op.open{e_atom}, ops}, Cd0.Atom.loc{m}, 2n+m,
        {Fa.Code.flat(mk(Nv.Ops{Con{Nv.Op.open{e_atom}, ops}, Cd0.Atom.loc{m}, 2n+m}), o, env0, n0, bs, u) == Fa.Flat.stuck(bs, u) : Fa.Flat},
        +tail => +et =>
          %Equal.sym(Cd0.Code, mk(Nv.Ops{Con{Nv.Op.open{e_atom}, ops}, Cd0.Atom.loc{m}, 2n+m}),
            Nv.Ops.code(Con{Nv.Op.open{e_atom}, ops}, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{2n+m}, tail}}), et) :
            {Fa.Code.flat(_, o, env0, n0, bs, u) == Fa.Flat.stuck(bs, u) : Fa.Flat}
          hops(Cd0.Code.open{e_atom, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{2n+m}, tail}}},
            +env => +n => +elen => +ep =>
              flat.open.stuck(Fa.Env.sym(env, e_atom), n, bs, u,
                x => y => n2 => Fa.Code.flat(Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{2n+m}, tail}}, o, Fa.Env.push(Fa.Env.push(env, x), y), n2, bs, u),
                +x => +y => +n2 =>
                  +elen2 : {EnvLen(Fa.Env.push(Fa.Env.push(env, x), y)) == 2n+m : Nat} =
                    Equal.trans(Nat, EnvLen(Fa.Env.push(Fa.Env.push(env, x), y)), 1n+EnvLen(Fa.Env.push(env, x)), 2n+m,
                      env.len.push(Fa.Env.push(env, x), y),
                      Equal.cong(Nat, Nat, z => 1n+z, EnvLen(Fa.Env.push(env, x)), 1n+m,
                        Equal.trans(Nat, EnvLen(Fa.Env.push(env, x)), 1n+EnvLen(env), 1n+m, env.len.push(env, x), Equal.cong(Nat, Nat, z => 1n+z, EnvLen(env), m, elen))))
                  +hlt1 : {Nat.is_lt(1n, EnvLen(env)) == True{} : Bool} =
                    (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(1n, _) == True{} : Bool}; K.lt.le.lt(1n, 3n, m, {==}, hm3))
                  +ep2 : {EnvAt(Fa.Env.push(Fa.Env.push(env, x), y), 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym} =
                    Equal.trans(Fa.Sym, EnvAt(Fa.Env.push(Fa.Env.push(env, x), y), 1n), EnvAt(env, 1n), Fa.Sym.list{i_p, BadSym(), p_rest},
                      env.at.push2.old(env, x, y, 1n, hlt1), ep)
                  two_bad.p_unpair(False{}, o, Fa.Env.push(Fa.Env.push(env, x), y), n2, bs, u, 2n+m, i_p, p_rest, tail, elen2, ep2))))
    case 1n+(+q):
      two_bad.entry_open(q, Cd0.Atom.loc{1n+m}, 2n+m, Con{Nv.Op.open{e_atom}, ops}, o, env0, n0, bs, u, i_p, p_rest, mk, hmk,
        K.le.succ(3n, 1n+m, K.le.succ(3n, m, hm3)),
        +c => hc => hops(Cd0.Code.open{e_atom, c},
          +env => +n => +elen => +ep =>
            flat.open.stuck(Fa.Env.sym(env, e_atom), n, bs, u,
              x => y => n2 => Fa.Code.flat(c, o, Fa.Env.push(Fa.Env.push(env, x), y), n2, bs, u),
              +x => +y => +n2 =>
                +elen2 : {EnvLen(Fa.Env.push(Fa.Env.push(env, x), y)) == 2n+m : Nat} =
                  Equal.trans(Nat, EnvLen(Fa.Env.push(Fa.Env.push(env, x), y)), 1n+EnvLen(Fa.Env.push(env, x)), 2n+m,
                    env.len.push(Fa.Env.push(env, x), y),
                    Equal.cong(Nat, Nat, z => 1n+z, EnvLen(Fa.Env.push(env, x)), 1n+m,
                      Equal.trans(Nat, EnvLen(Fa.Env.push(env, x)), 1n+EnvLen(env), 1n+m, env.len.push(env, x), Equal.cong(Nat, Nat, z => 1n+z, EnvLen(env), m, elen))))
                +hlt1 : {Nat.is_lt(1n, EnvLen(env)) == True{} : Bool} =
                  (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(1n, _) == True{} : Bool}; K.lt.le.lt(1n, 3n, m, {==}, hm3))
                +ep2 : {EnvAt(Fa.Env.push(Fa.Env.push(env, x), y), 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym} =
                  Equal.trans(Fa.Sym, EnvAt(Fa.Env.push(Fa.Env.push(env, x), y), 1n), EnvAt(env, 1n), Fa.Sym.list{i_p, BadSym(), p_rest},
                    env.at.push2.old(env, x, y, 1n, hlt1), ep)
                hc(Fa.Env.push(Fa.Env.push(env, x), y), n2, elen2, ep2))))

def ModeIsTwoOrCase(o: Nv.Mode) -> Bool:
  match o:
    case Nv.Mode.two{}:
      True{}
    case Nv.Mode.case{_}:
      True{}
    case _:
      False{}

def mat.mode.two.case(b: Bool, +m: Nat) -> {ModeIsTwoOrCase(Nv.Mat.mode.case(b, m)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def mat.mode.two.ok2(+t0: Bool, +ds_rest: List<&2, Nv.Pend>, mf: Maybe<&2, Nat>) ->
  {ModeIsTwoOrCase(Nv.Mat.mode(Con{Nv.Pend.two{t0}, ds_rest}, mf)) == True{} : Bool}:
  match mf:
    case None{}:
      {==}
    case Some{+m}:
      mat.mode.two.case(Nat.is_lt(m, 16n), m)

def two_bad.mat.go(o_m: Nv.Mode, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +k_m: List<&2, Word(8n)>, +t0: Bool, +ds_rest: List<&2, Nv.Pend>,
  +sh: List<&2, Bool>, +ch: Cd0.Code, +sm: List<&2, Bool>, +cm: Cd0.Code,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +i_p: Nat, +p_rest: Fa.Sym,
  +elen: {EnvLen(env) == 3n : Nat}, +ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym},
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  hmode: {ModeIsTwoOrCase(o_m) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Mat.code(Some{k}, o_m, k_m, Con{Nv.Pend.two{t0}, ds_rest}, sh, ch, sm, cm)),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match o_m hmode:
    case Nv.Mode.two{} _:
      +c_in : Cd0.Code = Cd0.Code.con{Cd0.Atom.loc{6n}, Cd0.Atom.loc{4n}, Cd0.Code.con{Nv.Atom.flag(False{}), Cd0.Atom.loc{7n},
        Cd0.Code.mat{Cd0.Atom.loc{5n}, k_m,
          Nv.Code.trim(Some{k}, sh, sm, Nv.Atom.e(), 9n, Nv.Mat.hit(Nv.Mode.two{}, Con{Nv.Pend.two{t0}, ds_rest}), Cd0.Atom.loc{8n}, ch),
          Cd0.Code.con{Cd0.Atom.loc{5n}, Cd0.Atom.loc{8n}, Cd0.Code.con{Nv.Atom.flag(False{}), Cd0.Atom.loc{9n},
            Nv.Code.trim(Some{k}, sm, sh, Nv.Atom.e(), 11n, Nv.Mat.miss(Nv.Mode.two{}, Con{Nv.Pend.two{t0}, ds_rest}), Cd0.Atom.loc{10n}, cm)}}}}}
      +ew : {Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}}) ==
             Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}} : Cd0.Code} =
        Equal.trans(Cd0.Code,
          Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}}),
          Cd0.Code.open{Nv.Atom.p(), Who.Code.with(fd, Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in})},
          Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}},
          code.with.open(fd, Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}),
          Equal.cong(Cd0.Code, Cd0.Code, z => Cd0.Code.open{Nv.Atom.p(), z},
            Who.Code.with(fd, Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}),
            Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)},
            code.with.split(fd, False{}, Cd0.Atom.loc{3n}, c_in)))
      +ef = two_bad.p_split(fd, False{}, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u, i_p, p_rest, Who.Code.with(fd, c_in), elen, ep)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}}),
        Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}}, ew) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Flat, Fa.Code.flat(Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}}, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u),
        Fa.Flat.stuck(bs, u), ef) : FlatRefOk(_, sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))
    case Nv.Mode.case{+r} _:
      +c_h = Nv.Mat.case.code(Some{k}, Nv.Ops.rebuild(Nv.Atoms.from(r, 5n, Nil{}), Cd0.Atom.loc{4n}, Nat.add(5n, r), Nil{}), sh, sm, Nv.Mat.hit(Nv.Mode.case{r}, Con{Nv.Pend.two{t0}, ds_rest}), ch)
      +c_m = Nv.Code.trim(Some{k}, sm, sh, Nv.Atom.e(), 5n, Nv.Mat.miss(Nv.Mode.case{r}, Con{Nv.Pend.two{t0}, ds_rest}), Nv.Atom.p(), cm)
      +ew : {Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, c_h, c_m}}) ==
             Cd0.Code.open{Nv.Atom.p(), Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, Who.Code.with(fd, c_h), Who.Code.with(fd, c_m)}} : Cd0.Code} =
        Equal.trans(Cd0.Code,
          Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, c_h, c_m}}),
          Cd0.Code.open{Nv.Atom.p(), Who.Code.with(fd, Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, c_h, c_m})},
          Cd0.Code.open{Nv.Atom.p(), Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, Who.Code.with(fd, c_h), Who.Code.with(fd, c_m)}},
          code.with.open(fd, Nv.Atom.p(), Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, c_h, c_m}),
          Equal.cong(Cd0.Code, Cd0.Code, z => Cd0.Code.open{Nv.Atom.p(), z},
            Who.Code.with(fd, Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, c_h, c_m}),
            Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, Who.Code.with(fd, c_h), Who.Code.with(fd, c_m)},
            code.with.case(fd, Cd0.Atom.loc{3n}, k_m, r, c_h, c_m)))
      +ef = two_bad.p_case(k_m, r, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u, i_p, p_rest, Who.Code.with(fd, c_h), Who.Code.with(fd, c_m), elen, ep)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, c_h, c_m}}),
        Cd0.Code.open{Nv.Atom.p(), Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, Who.Code.with(fd, c_h), Who.Code.with(fd, c_m)}}, ew) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Flat, Fa.Code.flat(Cd0.Code.open{Nv.Atom.p(), Cd0.Code.case{Cd0.Atom.loc{3n}, k_m, r, Who.Code.with(fd, c_h), Who.Code.with(fd, c_m)}}, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u),
        Fa.Flat.stuck(bs, u), ef) : FlatRefOk(_, sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))
    case Nv.Mode.one{} hf:
      K.ff(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Mat.code(Some{k}, Nv.Mode.one{}, k_m, Con{Nv.Pend.two{t0}, ds_rest}, sh, ch, sm, cm)),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), hf)
    case Nv.Mode.unit{} hf:
      K.ff(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Mat.code(Some{k}, Nv.Mode.unit{}, k_m, Con{Nv.Pend.two{t0}, ds_rest}, sh, ch, sm, cm)),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), hf)
    case Nv.Mode.none{} hf:
      K.ff(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Mat.code(Some{k}, Nv.Mode.none{}, k_m, Con{Nv.Pend.two{t0}, ds_rest}, sh, ch, sm, cm)),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), hf)

def two_bad.mat.outs(oh: Nv.Out, om: Nv.Out, +o_m: Nv.Mode, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +k_m: List<&2, Word(8n)>, +t0: Bool, +ds_rest: List<&2, Nv.Pend>,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +i_p: Nat, +p_rest: Fa.Sym,
  +elen: {EnvLen(env) == 3n : Nat}, +ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym},
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  hmode: {ModeIsTwoOrCase(o_m) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Mat.out(Some{k}, Con{Nv.Pend.two{t0}, ds_rest}, o_m, k_m, oh, om))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match oh om:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      two_bad.mat.go(o_m, fd, s, k0, ns, sg, k, k_m, t0, ds_rest, sh, ch, sm, cm, env, n, bs, u, i_p, p_rest, elen, ep, hbs, hmode)

def two_bad.lam.out(ob: Nv.Out, +q: Bk.Quan, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +t0: Bool, +ds_rest: List<&2, Nv.Pend>,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +i_p: Nat, +p_rest: Fa.Sym,
  +elen: {EnvLen(env) == 3n : Nat}, +ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym},
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, Con{Nv.Pend.two{t0}, ds_rest}, q, ob))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match ob:
    case Nv.Out{+sb, +cb, _, _, _}:
      +c_in : Cd0.Code = Cd0.Code.con{Cd0.Atom.loc{6n}, Cd0.Atom.loc{4n}, Cd0.Code.con{Nv.Atom.flag(False{}), Cd0.Atom.loc{7n},
        Nv.Lam.bind(Some{k}, q, sb, Cd0.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t0}, ds_rest}, Cd0.Atom.loc{8n}, cb)}}
      +ew : {Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, c_in}}) ==
             Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}} : Cd0.Code} =
        Equal.trans(Cd0.Code,
          Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, c_in}}),
          Cd0.Code.open{Nv.Atom.p(), Who.Code.with(fd, Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, c_in})},
          Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}},
          code.with.open(fd, Nv.Atom.p(), Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, c_in}),
          Equal.cong(Cd0.Code, Cd0.Code, z => Cd0.Code.open{Nv.Atom.p(), z},
            Who.Code.with(fd, Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, c_in}),
            Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)},
            code.with.split(fd, Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, c_in)))
      +ef = two_bad.p_split(fd, Cd0.Quan.is_dead(q), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u, i_p, p_rest, Who.Code.with(fd, c_in), elen, ep)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, c_in}}),
        Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}}, ew) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Flat, Fa.Code.flat(Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{Cd0.Quan.is_dead(q), Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}}, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u),
        Fa.Flat.stuck(bs, u), ef) : FlatRefOk(_, sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))

def two_bad.prj.out(oh: Nv.Out, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +t0: Bool, +ds_rest: List<&2, Nv.Pend>,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +i_p: Nat, +p_rest: Fa.Sym,
  +elen: {EnvLen(env) == 3n : Nat}, +ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym},
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Prj.out(Some{k}, Con{Nv.Pend.two{t0}, ds_rest}, oh))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match oh:
    case Nv.Out{_, +ch, _, _, _}:
      +c_in : Cd0.Code = Cd0.Code.con{Cd0.Atom.loc{6n}, Cd0.Atom.loc{4n}, Cd0.Code.con{Nv.Atom.flag(False{}), Cd0.Atom.loc{7n},
        Cd0.Code.con{Cd0.Atom.loc{5n}, Cd0.Atom.loc{8n}, Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{9n}, Nv.Atom.all()], ch}}}}
      +ew : {Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}}) ==
             Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}} : Cd0.Code} =
        Equal.trans(Cd0.Code,
          Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}}),
          Cd0.Code.open{Nv.Atom.p(), Who.Code.with(fd, Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in})},
          Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}},
          code.with.open(fd, Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}),
          Equal.cong(Cd0.Code, Cd0.Code, z => Cd0.Code.open{Nv.Atom.p(), z},
            Who.Code.with(fd, Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}),
            Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)},
            code.with.split(fd, False{}, Cd0.Atom.loc{3n}, c_in)))
      +ef = two_bad.p_split(fd, False{}, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u, i_p, p_rest, Who.Code.with(fd, c_in), elen, ep)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, c_in}}),
        Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}}, ew) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Flat, Fa.Code.flat(Cd0.Code.open{Nv.Atom.p(), Cd0.Code.split{False{}, Cd0.Atom.loc{3n}, Who.Code.with(fd, c_in)}}, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u),
        Fa.Flat.stuck(bs, u), ef) : FlatRefOk(_, sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))

def two_bad.call_arg.v(v: Maybe<&2, Nat>, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +dead: Bool, +sf: List<&2, Bool>, +t1: Bool, +t0: Bool, +ds_rest: List<&2, Nv.Pend>, +cf: Cd0.Code,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +i_p: Nat, +p_rest: Fa.Sym,
  +elen: {EnvLen(env) == 3n : Nat}, +ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym},
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Call.arg.code(Some{k}, v, dead, sf, t1, Con{Nv.Pend.two{t0}, ds_rest}, cf)),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match v:
    case None{}:
      +c_tail : Cd0.Code = Cd0.Code.con{Cd0.Atom.loc{7n}, Cd0.Atom.loc{4n}, Cd0.Code.con{Nv.Atom.flag(False{}), Cd0.Atom.loc{8n},
        Cd0.Code.con{Cd0.Atom.loc{6n}, Cd0.Atom.loc{9n}, Cd0.Code.con{Cd0.Atom.loc{5n}, Cd0.Atom.loc{10n},
          Cd0.Code.con{Cd0.Atom.bad{}, Cd0.Atom.loc{11n}, Cd0.Code.con{Nv.Atom.flag(dead), Cd0.Atom.loc{12n},
            Nv.Code.trim(Some{k}, sf, Nil{}, Nv.Atom.e(), 14n, Con{Nv.Pend.arg{t1}, Nv.Pend.args(Con{Nv.Pend.two{t0}, ds_rest})}, Cd0.Atom.loc{13n}, cf)}}}}}}
      +ew : {Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{3n}, c_tail}}) ==
             Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{3n}, Who.Code.with(fd, c_tail)}} : Cd0.Code} =
        Equal.trans(Cd0.Code,
          Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{3n}, c_tail}}),
          Cd0.Code.open{Nv.Atom.p(), Who.Code.with(fd, Cd0.Code.unpair{Cd0.Atom.loc{3n}, c_tail})},
          Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{3n}, Who.Code.with(fd, c_tail)}},
          code.with.open(fd, Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{3n}, c_tail}),
          Equal.cong(Cd0.Code, Cd0.Code, z => Cd0.Code.open{Nv.Atom.p(), z},
            Who.Code.with(fd, Cd0.Code.unpair{Cd0.Atom.loc{3n}, c_tail}),
            Cd0.Code.unpair{Cd0.Atom.loc{3n}, Who.Code.with(fd, c_tail)},
            code.with.unpair(fd, Cd0.Atom.loc{3n}, c_tail)))
      +ef = two_bad.p_unpair(fd, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u, 3n, i_p, p_rest, Who.Code.with(fd, c_tail), elen, ep)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{3n}, c_tail}}),
        Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{3n}, Who.Code.with(fd, c_tail)}}, ew) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Flat, Fa.Code.flat(Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{3n}, Who.Code.with(fd, c_tail)}}, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u),
        Fa.Flat.stuck(bs, u), ef) : FlatRefOk(_, sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))
    case Some{+i}:
      +one = Nv.Mask.one(i)
      +ds2 : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      +ef : {Fa.Code.flat(Who.Code.with(fd, Nv.Call.arg.found(Some{k}, Nv.Ops.entry(Nv.Mask.rank(sf, i), Nv.Atom.e(), 3n, Nil{}), dead, sf, one, t1, ds2, cf)), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u) == Fa.Flat.stuck(bs, u) : Fa.Flat} =
        two_bad.entry_open(Nv.Mask.rank(sf, i), Nv.Atom.e(), 3n, Nil{}, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u, i_p, p_rest,
          o_e => Who.Code.with(fd, Nv.Call.arg.found(Some{k}, o_e, dead, sf, one, t1, ds2, cf)),
          +ops2 => +x2 => +m2 => P => cont =>
            +tail_raw : Cd0.Code = Cd0.Code.con{Cd0.Atom.loc{4n+m2}, Cd0.Atom.loc{1n+m2}, Cd0.Code.con{Nv.Atom.flag(False{}), Cd0.Atom.loc{5n+m2},
              Cd0.Code.con{Cd0.Atom.loc{3n+m2}, Cd0.Atom.loc{6n+m2}, Cd0.Code.con{Cd0.Atom.loc{2n+m2}, Cd0.Atom.loc{7n+m2},
                Cd0.Code.con{x2, Cd0.Atom.loc{8n+m2}, Cd0.Code.con{Nv.Atom.flag(dead), Cd0.Atom.loc{9n+m2},
                  Nv.Code.trim(Some{k}, sf, one, Nv.Atom.e(), 11n+m2, Con{Nv.Pend.arg{t1}, Nv.Pend.args(ds2)}, Cd0.Atom.loc{10n+m2}, cf)}}}}}}
            +et1 : {Who.Code.with(fd, Nv.Ops.code(ops2, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}})) ==
                    Nv.Ops.code(ops2, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}})) : Cd0.Code} =
              code.with.ops(fd, ops2, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}})
            +et2 : {Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}}) ==
                    Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, Who.Code.with(fd, tail_raw)}} : Cd0.Code} =
              Equal.trans(Cd0.Code,
                Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}}),
                Cd0.Code.open{Nv.Atom.p(), Who.Code.with(fd, Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw})},
                Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, Who.Code.with(fd, tail_raw)}},
                code.with.open(fd, Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}),
                Equal.cong(Cd0.Code, Cd0.Code, z => Cd0.Code.open{Nv.Atom.p(), z},
                  Who.Code.with(fd, Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}),
                  Cd0.Code.unpair{Cd0.Atom.loc{m2}, Who.Code.with(fd, tail_raw)},
                  code.with.unpair(fd, Cd0.Atom.loc{m2}, tail_raw)))
            cont(Who.Code.with(fd, tail_raw),
             Equal.trans(Cd0.Code,
               Who.Code.with(fd, Nv.Ops.code(ops2, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}})),
               Nv.Ops.code(ops2, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}})),
               Nv.Ops.code(ops2, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, Who.Code.with(fd, tail_raw)}}),
               et1, Equal.cong(Cd0.Code, Cd0.Code, z => Nv.Ops.code(ops2, z),
                 Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, tail_raw}}),
                 Cd0.Code.open{Nv.Atom.p(), Cd0.Code.unpair{Cd0.Atom.loc{m2}, Who.Code.with(fd, tail_raw)}}, et2))),
          {==},
          +c => hc => hc(env, n, elen, ep))
      %Equal.sym(Fa.Flat, Fa.Code.flat(Who.Code.with(fd, Nv.Call.arg.found(Some{k}, Nv.Ops.entry(Nv.Mask.rank(sf, i), Nv.Atom.e(), 3n, Nil{}), dead, sf, one, t1, ds2, cf)), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u),
        Fa.Flat.stuck(bs, u), ef) : FlatRefOk(_, sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))

def leaf.flat.ref_ok.of(+fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  o: Nv.Out, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  ho: OutRefOk(o, sg, None{}),
  henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u), hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(o)), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match o ho:
    case Nv.Out{_, +c, _, _, _} Tuple{hc, _}:
      code.flat.ref_ok(Who.Code.with(fd, c), s, k0, ns, sg, None{}, env, n, bs, u, cd0.ref_ok.with(fd, c, sg, None{}, hc), Unit{}, henv, hbs)

def two_bad.app.out(o: Nv.Call, of: Nv.Out, ox: Nv.Out, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +dead: Bool, +t0: Bool, +ds_rest: List<&2, Nv.Pend>,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +i_p: Nat, +p_rest: Fa.Sym,
  hof: OutRefOk(of, sg, Nv.Call.in_tree(o, Some{k})), hox: OutRefOk(ox, sg, None{}),
  +elen: {EnvLen(env) == 3n : Nat}, +ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u), +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.App.out(Some{k}, o, dead, Con{Nv.Pend.two{t0}, ds_rest}, of, ox))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match o of ox hof hox:
    case Nv.Call.arg{+v, +t1} Nv.Out{+sf, +cf, _, _, _} _ _ _:
      two_bad.call_arg.v(v, fd, s, k0, ns, sg, k, dead, sf, t1, t0, ds_rest, cf, env, n, bs, u, i_p, p_rest, elen, ep, hbs)
    case Nv.Call.run{} Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _} Tuple{hcf, Tuple{_, Tuple{haf, hp}}} Tuple{hcx, Tuple{hrx, _}}:
      +ol = Nv.Out.leaf(Con{Nv.Pend.two{t0}, ds_rest}, Some{k}, Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)))
      +ho = out.leaf.ref_ok(Con{Nv.Pend.two{t0}, ds_rest}, Some{k},
        Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), sg, None{},
        call.run.out.ref_ok(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), sg, hp, hcf, haf, code.pick.ref_ok(dead, cx, rx, sg, None{}, hcx, hrx)))
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, ol, env, n, bs, u, ho, henv, hbs)

def term.two_bad.ref_ok(t: Bk.Term, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +hd: Maybe<&2, Bool>, +t0: Bool, +ds_rest: List<&2, Nv.Pend>,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +i_p: Nat, +p_rest: Fa.Sym,
  +elen: {EnvLen(env) == 3n : Nat}, +ep: {EnvAt(env, 1n) == Fa.Sym.list{i_p, BadSym(), p_rest} : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u), +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Term.out(sg, t, tn, Some{k}, hd, Con{Nv.Pend.two{t0}, ds_rest}))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match t:
    case Bk.Term.Var{+i}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Var.out(i, List.get(&2, Bool, tn, i))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Var.out(i, List.get(&2, Bool, tn, i)), sg, None{}, var.out.ref_ok(i, List.get(&2, Bool, tn, i), sg)), henv, hbs)
    case Bk.Term.Ref{+j}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Ref.out(j, Nm.Trie.get(Nv.Sig, j, sg))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Ref.out(j, Nm.Trie.get(Nv.Sig, j, sg)), sg, None{}, ref.out.ref_ok(j, Nm.Trie.get(Nv.Sig, j, sg), sg, {==})), henv, hbs)
    case Bk.Term.Ann{+x, _}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Ann.out(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Ann.out(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), sg, None{},
          ann.out.ref_ok(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), sg, term.out.ref_ok(sg, x, tn, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Let{+q, +v, +f}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Let.out(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Let.out(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{})), sg, None{},
          let.out.ref_ok(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}), sg,
            term.out.ref_ok(sg, v, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Min{+a, +b}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Min.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Min.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), sg, None{},
          min.out.ref_ok(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}), sg,
            term.out.ref_ok(sg, a, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, b, tn, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Lam{+q, +b}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      two_bad.lam.out(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(q), ds), tn}, Some{k}, None{}, Nv.Lam.rest(ds)),
        q, fd, s, k0, ns, sg, k, t0, ds_rest, env, n, bs, u, i_p, p_rest, elen, ep, hbs)
    case Bk.Term.App{+q, +f, +x}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd0.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(Some{k}), dead), x, tn)
      two_bad.app.out(o,
        Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, Some{k}), Some{tk}, Nv.Call.args(o, ds)),
        Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}),
        fd, s, k0, ns, sg, k, dead, t0, ds_rest, env, n, bs, u, i_p, p_rest,
        term.out.ref_ok(sg, f, tn, Nv.Call.in_tree(o, Some{k}), Some{tk}, Nv.Call.args(o, ds)),
        term.out.ref_ok(sg, x, tn, None{}, None{}, Nil{}), elen, ep, henv, hbs)
    case Bk.Term.Tup{+q, +a, +b}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Tup.out(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Tup.out(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), sg, None{},
          tup.out.ref_ok(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}), sg,
            term.out.ref_ok(sg, a, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, b, tn, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Prj{+h}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      two_bad.prj.out(Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Prj.rest(ds)),
        fd, s, k0, ns, sg, k, t0, ds_rest, env, n, bs, u, i_p, p_rest, elen, ep, hbs)
    case Bk.Term.Mat{+k_m, +h, +m}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      +o_m = Nv.Mat.mode(ds, Nv.Mat.fields(h))
      two_bad.mat.outs(Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Mat.hit(o_m, ds)), Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(o_m, ds)),
        o_m, fd, s, k0, ns, sg, k, k_m, t0, ds_rest, env, n, bs, u, i_p, p_rest, elen, ep, hbs, mat.mode.two.ok2(t0, ds_rest, Nv.Mat.fields(h)))
    case Bk.Term.Efq{}:
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.stuck{}), Cd0.Code.stuck{}, code.with.stuck(fd)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))
    case Bk.Term.Lab{+j}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.lab{j}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.lab{j}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Rfl{}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.rfl{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.rfl{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Rwt{+e, _, +f}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Rwt.out(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Rwt.out(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})), sg, None{},
          rwt.out.ref_ok(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), sg,
            term.out.ref_ok(sg, e, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, f, tn, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Typ{_}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.All{_, _, _}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Sig{_, _, _}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Enu{_}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Eql{_, _, _}:
      +ds : List<&2, Nv.Pend> = Con{Nv.Pend.two{t0}, ds_rest}
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)

# CountTrue, MaskBound, BadList, Ops symbolic execution
# -----------------------------------------------------

def CountTrue(m: List<&2, Bool>) -> Nat:
  match m:
    case Nil{}:
      0n
    case Con{True{}, rest}:
      1n+CountTrue(rest)
    case Con{False{}, rest}:
      CountTrue(rest)

def MaskBound(m: List<&2, Bool>, L: Nat) -> Bool:
  match m L:
    case Nil{} _:
      True{}
    case Con{False{}, rest} 0n:
      MaskBound(rest, 0n)
    case Con{True{}, _} 0n:
      False{}
    case Con{_, rest} 1n+p:
      MaskBound(rest, p)

def mask.bound.zero(m: List<&2, Bool>, h: {MaskBound(m, 0n) == True{} : Bool}) -> {CountTrue(m) == 0n : Nat}:
  match m h:
    case Nil{} _:
      {==}
    case Con{False{}, +rest} h0:
      mask.bound.zero(rest, h0)
    case Con{True{}, +rest} hf:
      K.ff({1n+CountTrue(rest) == 0n : Nat}, hf)

def mask.bound.tail(m: List<&2, Bool>, +L: Nat, h: {MaskBound(m, 1n+L) == True{} : Bool}) ->
  {MaskBound(Nv.Mask.tail(m), L) == True{} : Bool}:
  match m h:
    case Nil{} _:
      {==}
    case Con{True{}, _} h0:
      h0
    case Con{False{}, _} h0:
      h0

def mask.bound.or(a: List<&2, Bool>, b: List<&2, Bool>, L: Nat,
  ha: {MaskBound(a, L) == True{} : Bool}, hb: {MaskBound(b, L) == True{} : Bool}) ->
  {MaskBound(Nv.Mask.or(a, b), L) == True{} : Bool}:
  match a b L ha hb:
    case Nil{} _ _ _ hb0:
      hb0
    case Con{_, _} Nil{} _ ha0 _:
      ha0
    case Con{False{}, +xs} Con{False{}, +ys} 0n ha0 hb0:
      mask.bound.or(xs, ys, 0n, ha0, hb0)
    case Con{True{}, +xs} Con{+b0, +ys} 0n hf _:
      K.ff({MaskBound(Nv.Mask.or(Con{True{}, xs}, Con{b0, ys}), 0n) == True{} : Bool}, hf)
    case Con{False{}, +xs} Con{True{}, +ys} 0n _ hf:
      K.ff({MaskBound(Nv.Mask.or(Con{False{}, xs}, Con{True{}, ys}), 0n) == True{} : Bool}, hf)
    case Con{+a0, +xs} Con{+b0, +ys} 1n+(+p) ha0 hb0:
      mask.bound.or(xs, ys, p, mask.bound.tail(Con{a0, xs}, p, ha0), mask.bound.tail(Con{b0, ys}, p, hb0))

def mask.bound.one(tn: List<&2, Bool>, i: Nat, +b: Bool,
  h: {List.get(&2, Bool, tn, i) == Some{b} : Maybe<&2, Bool>}) ->
  {MaskBound(Nv.Mask.one(i), List.length(&2, Bool, tn)) == True{} : Bool}:
  match tn i h:
    case Nil{} 0n e:
      K.ff({MaskBound([True{}], 0n) == True{} : Bool}, Equal.cong(Maybe<&2, Bool>, Bool, z => Maybe.is_some(&2, Bool, z), None{}, Some{b}, e))
    case Nil{} 1n+(+p) e:
      K.ff({MaskBound(Con{False{}, Nv.Mask.one(p)}, 0n) == True{} : Bool}, Equal.cong(Maybe<&2, Bool>, Bool, z => Maybe.is_some(&2, Bool, z), None{}, Some{b}, e))
    case Con{_, _} 0n _:
      {==}
    case Con{_, +rest} 1n+(+p) h0:
      mask.bound.one(rest, p, b, h0)

def Out.s(o: Nv.Out) -> List<&2, Bool>:
  match o:
    case Nv.Out{s, _, _, _, _}:
      s

def out.leaf.s(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Out) ->
  {Out.s(Nv.Out.leaf(ds, me, o)) == Out.s(o) : List<&2, Bool>}:
  match ds me o:
    case Nil{} None{} Nv.Out{_, _, _, _, _}:
      {==}
    case Nil{} Some{_} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{_, _} _ Nv.Out{_, _, _, _, _}:
      {==}

def fun.out.s(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +d: Bool, +s: List<&2, Bool>, +c: Cd0.Code) ->
  {Out.s(Nv.Fun.out(ds, me, d, s, c)) == s : List<&2, Bool>}:
  match ds me:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      {==}
    case Con{_, _} _:
      {==}

def call.arg.out.s(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +s: List<&2, Bool>, +c: Cd0.Code) ->
  {Out.s(Nv.Call.arg.out(ds, me, s, c)) == s : List<&2, Bool>}:
  match ds me:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      {==}
    case Con{_, _} _:
      {==}

def var.out.bound(+i: Nat, t: Maybe<&2, Bool>, +tn: List<&2, Bool>, e: {List.get(&2, Bool, tn, i) == t : Maybe<&2, Bool>}) ->
  {MaskBound(Out.s(Nv.Var.out(i, t)), List.length(&2, Bool, tn)) == True{} : Bool}:
  match t e:
    case Some{False{}} e0:
      mask.bound.one(tn, i, False{}, e0)
    case Some{True{}} e0:
      mask.bound.one(tn, i, True{}, e0)
    case None{} _:
      {==}

def ref.out.bound(+k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>, +L: Nat) ->
  {MaskBound(Out.s(Nv.Ref.out(k, g)), L) == True{} : Bool}:
  match g:
    case Some{Nv.Sig.fun{_}}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case None{}:
      {==}

def let.dead.bound(has: Bool, +sf: List<&2, Bool>, +cf: Cd0.Code, +sv: List<&2, Bool>, +rv: Cd0.Code, +L: Nat,
  hf: {MaskBound(sf, 1n+L) == True{} : Bool}, hv: {MaskBound(sv, L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Let.dead(has, sf, cf, sv, rv)), L) == True{} : Bool}:
  match has:
    case True{}:
      mask.bound.or(Nv.Mask.tail(sf), sv, L, mask.bound.tail(sf, L, hf), hv)
    case False{}:
      mask.bound.tail(sf, L, hf)

def let.out.bound(q: Bk.Quan, ov: Nv.Out, of: Nv.Out, +L: Nat,
  hv: {MaskBound(Out.s(ov), L) == True{} : Bool}, hf: {MaskBound(Out.s(of), 1n+L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Let.out(q, ov, of)), L) == True{} : Bool}:
  match q ov of hv hf:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _} hv0 hf0:
      let.dead.bound(Nv.Mask.head(sf), sf, cf, sv, rv, L, hf0, hv0)
    case Bk.Quan.Q1{} Nv.Out{+sv, _, _, _, _} Nv.Out{+sf, _, _, _, _} hv0 hf0:
      mask.bound.or(Nv.Mask.tail(sf), sv, L, mask.bound.tail(sf, L, hf0), hv0)
    case Bk.Quan.Q2{} Nv.Out{+sv, _, _, _, _} Nv.Out{+sf, _, _, _, _} hv0 hf0:
      mask.bound.or(Nv.Mask.tail(sf), sv, L, mask.bound.tail(sf, L, hf0), hv0)

def tup.out.of.bound(v: Maybe<&2, Cd0.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, +ca: Cd0.Code, +ra: Cd0.Code, +sb: List<&2, Bool>, +cb: Cd0.Code, +rb: Cd0.Code, +L: Nat,
  ha: {MaskBound(sa, L) == True{} : Bool}, hb: {MaskBound(sb, L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Tup.out.of(v, q, sa, ca, ra, sb, cb, rb)), L) == True{} : Bool}:
  match v:
    case Some{_}:
      {==}
    case None{}:
      mask.bound.or(sa, sb, L, ha, hb)

def call.run.out.bound(+dead: Bool, p: Nv.Spine, +sf: List<&2, Bool>, +cf: Cd0.Code, +af: Cd0.Code, +sx: List<&2, Bool>, +x: Cd0.Code, +L: Nat,
  hf: {MaskBound(sf, L) == True{} : Bool}, hx: {MaskBound(sx, L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Call.run.out(dead, p, sf, cf, af, sx, x)), L) == True{} : Bool}:
  match p:
    case Nv.Spine.of{_, _, 1n+_}:
      mask.bound.or(sf, sx, L, hf, hx)
    case Nv.Spine.of{_, _, 0n}:
      mask.bound.or(sf, sx, L, hf, hx)
    case Nv.Spine.none{}:
      mask.bound.or(sf, sx, L, hf, hx)

def CallModeOk(o: Nv.Call, +tn: List<&2, Bool>) -> Data:
  match o:
    case Nv.Call.arg{Some{i}, _}:
      Sigma<&2, &2, Bool, b => {List.get(&2, Bool, tn, i) == Some{b} : Maybe<&2, Bool>}>
    case Nv.Call.arg{None{}, _}:
      Unit
    case Nv.Call.run{}:
      Unit

def MaybeVarOk(v: Maybe<&2, Nat>, +tn: List<&2, Bool>) -> Data:
  match v:
    case Some{i}:
      Sigma<&2, &2, Bool, b => {List.get(&2, Bool, tn, i) == Some{b} : Maybe<&2, Bool>}>
    case None{}:
      Unit

def call.mode.raw.ok2(raw_ok: Bool, v: Maybe<&2, Nat>, +tn: List<&2, Bool>, hv: MaybeVarOk(v, tn)) ->
  CallModeOk(Nv.Call.mode.raw(raw_ok, v), tn):
  match raw_ok v hv:
    case True{} Some{_} hv0:
      hv0
    case True{} None{} hv0:
      hv0
    case False{} _ _:
      Unit{}

def call.mode.var.ok(+raw_ok: Bool, +v: Nat, t: Maybe<&2, Bool>, +tn: List<&2, Bool>,
  et: {List.get(&2, Bool, tn, v) == t : Maybe<&2, Bool>}) -> CallModeOk(Nv.Call.mode.var(raw_ok, v, t), tn):
  match t et:
    case Some{False{}} e0:
      (False{}, e0)
    case Some{True{}} e0:
      call.mode.raw.ok2(raw_ok, Some{v}, tn, (True{}, e0))
    case None{} _:
      call.mode.raw.ok2(raw_ok, None{}, tn, Unit{})

def call.mode.ok(tk: Bool, +raw_ok: Bool, x: Bk.Term, +tn: List<&2, Bool>) -> CallModeOk(Nv.Call.mode(tk, raw_ok, x, tn), tn):
  match tk x:
    case True{} Bk.Term.Var{+v}:
      call.mode.var.ok(raw_ok, v, List.get(&2, Bool, tn, v), tn, {==})
    case False{} _:
      Unit{}
    case True{} Bk.Term.Ref{_}:
      Unit{}
    case True{} Bk.Term.Ann{_, _}:
      Unit{}
    case True{} Bk.Term.Let{_, _, _}:
      Unit{}
    case True{} Bk.Term.Min{_, _}:
      Unit{}
    case True{} Bk.Term.Lam{_, _}:
      Unit{}
    case True{} Bk.Term.App{_, _, _}:
      Unit{}
    case True{} Bk.Term.Tup{_, _, _}:
      Unit{}
    case True{} Bk.Term.Prj{_}:
      Unit{}
    case True{} Bk.Term.Mat{_, _, _}:
      Unit{}
    case True{} Bk.Term.Efq{}:
      Unit{}
    case True{} Bk.Term.Lab{_}:
      Unit{}
    case True{} Bk.Term.Rfl{}:
      Unit{}
    case True{} Bk.Term.Rwt{_, _, _}:
      Unit{}
    case True{} Bk.Term.Typ{_}:
      Unit{}
    case True{} Bk.Term.All{_, _, _}:
      Unit{}
    case True{} Bk.Term.Sig{_, _, _}:
      Unit{}
    case True{} Bk.Term.Enu{_}:
      Unit{}
    case True{} Bk.Term.Eql{_, _, _}:
      Unit{}

def call.arg.needs.bound(v: Maybe<&2, Nat>, +sf: List<&2, Bool>, +tn: List<&2, Bool>,
  hv: MaybeVarOk(v, tn), hsf: {MaskBound(sf, List.length(&2, Bool, tn)) == True{} : Bool}) ->
  {MaskBound(Nv.Call.arg.needs(v, sf), List.length(&2, Bool, tn)) == True{} : Bool}:
  match v hv:
    case Some{+i} Tuple{+b, eb}:
      mask.bound.or(sf, Nv.Mask.one(i), List.length(&2, Bool, tn), hsf, mask.bound.one(tn, i, b, eb))
    case None{} _:
      hsf

def call.mode.arg.to_var(v: Maybe<&2, Nat>, +t1: Bool, +tn: List<&2, Bool>, h: CallModeOk(Nv.Call.arg{v, t1}, tn)) -> MaybeVarOk(v, tn):
  match v h:
    case Some{_} h0:
      h0
    case None{} h0:
      h0

def app.out.bound(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Call, +dead: Bool, +ds: List<&2, Nv.Pend>, of: Nv.Out, ox: Nv.Out, +tn: List<&2, Bool>,
  ho: CallModeOk(o, tn), hof: {MaskBound(Out.s(of), List.length(&2, Bool, tn)) == True{} : Bool}, hox: {MaskBound(Out.s(ox), List.length(&2, Bool, tn)) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.App.out(me, o, dead, ds, of, ox)), List.length(&2, Bool, tn)) == True{} : Bool}:
  match o of ox ho hof hox:
    case Nv.Call.arg{+v, +t1} Nv.Out{+sf, +cf, _, _, _} _ ho0 hsf _:
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Call.arg.out(ds, me, Nv.Call.arg.needs(v, sf), Nv.Call.arg.code(me, v, dead, sf, t1, ds, cf))), Nv.Call.arg.needs(v, sf),
        call.arg.out.s(ds, me, Nv.Call.arg.needs(v, sf), Nv.Call.arg.code(me, v, dead, sf, t1, ds, cf))) :
        {MaskBound(_, List.length(&2, Bool, tn)) == True{} : Bool}
      call.arg.needs.bound(v, sf, tn, call.mode.arg.to_var(v, t1, tn, ho0), hsf)
    case Nv.Call.run{} Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _} _ hsf hsx:
      +cr = Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx))
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, cr)), Out.s(cr), out.leaf.s(ds, me, cr)) :
        {MaskBound(_, List.length(&2, Bool, tn)) == True{} : Bool}
      call.run.out.bound(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), List.length(&2, Bool, tn), hsf, hsx)

def mat.needs.bound(o: Nv.Mode, +sh: List<&2, Bool>, +sm: List<&2, Bool>, +L: Nat,
  hh: {MaskBound(sh, L) == True{} : Bool}, hm: {MaskBound(sm, L) == True{} : Bool}) ->
  {MaskBound(Nv.Mat.needs(o, sh, sm), L) == True{} : Bool}:
  match o:
    case Nv.Mode.unit{}:
      hh
    case Nv.Mode.none{}:
      {==}
    case Nv.Mode.one{}:
      mask.bound.or(sh, sm, L, hh, hm)
    case Nv.Mode.two{}:
      mask.bound.or(sh, sm, L, hh, hm)
    case Nv.Mode.case{_}:
      mask.bound.or(sh, sm, L, hh, hm)

def ann.out.bound(ox: Nv.Out, +L: Nat, hx: {MaskBound(Out.s(ox), L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Ann.out(ox)), L) == True{} : Bool}:
  match ox hx:
    case Nv.Out{_, _, _, _, _} hx0:
      hx0

def min.out.bound(oa: Nv.Out, ob: Nv.Out, +L: Nat,
  ha: {MaskBound(Out.s(oa), L) == True{} : Bool}, hb: {MaskBound(Out.s(ob), L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Min.out(oa, ob)), L) == True{} : Bool}:
  match oa ob ha hb:
    case Nv.Out{+sa, _, _, _, _} Nv.Out{+sb, _, _, _, _} ha0 hb0:
      mask.bound.or(sa, sb, L, ha0, hb0)

def tup.out.bound(+q: Bk.Quan, oa: Nv.Out, ob: Nv.Out, +L: Nat,
  ha: {MaskBound(Out.s(oa), L) == True{} : Bool}, hb: {MaskBound(Out.s(ob), L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Tup.out(q, oa, ob)), L) == True{} : Bool}:
  match oa ob ha hb:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _} ha0 hb0:
      tup.out.of.bound(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, L, ha0, hb0)

def rwt.out.bound(oe: Nv.Out, of: Nv.Out, +L: Nat,
  he: {MaskBound(Out.s(oe), L) == True{} : Bool}, hf: {MaskBound(Out.s(of), L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Rwt.out(oe, of)), L) == True{} : Bool}:
  match oe of he hf:
    case Nv.Out{+se, _, _, _, _} Nv.Out{+sf, _, _, _, _} he0 hf0:
      mask.bound.or(se, sf, L, he0, hf0)

def lam.out.bound(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, +q: Bk.Quan, ob: Nv.Out, +L: Nat,
  hb: {MaskBound(Out.s(ob), 1n+L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Lam.out(me, ds, q, ob)), L) == True{} : Bool}:
  match ob hb:
    case Nv.Out{+sb, +cb, _, _, _} hb0:
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Fun.out(ds, me, Cd0.Quan.is_dead(q), Nv.Mask.tail(sb), Nv.Lam.code(me, q, Nv.Pend.some(ds), sb, cb))), Nv.Mask.tail(sb),
        fun.out.s(ds, me, Cd0.Quan.is_dead(q), Nv.Mask.tail(sb), Nv.Lam.code(me, q, Nv.Pend.some(ds), sb, cb))) : {MaskBound(_, L) == True{} : Bool}
      mask.bound.tail(sb, L, hb0)

def prj.out.bound(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, oh: Nv.Out, +L: Nat,
  hh: {MaskBound(Out.s(oh), L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Prj.out(me, ds, oh)), L) == True{} : Bool}:
  match oh hh:
    case Nv.Out{+sh, +ch, _, _, _} hh0:
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Fun.out(ds, me, False{}, sh, Nv.Prj.code(Nv.Pend.some(ds), ch))), sh,
        fun.out.s(ds, me, False{}, sh, Nv.Prj.code(Nv.Pend.some(ds), ch))) : {MaskBound(_, L) == True{} : Bool}
      hh0

def mat.out.bound(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, +o: Nv.Mode, +k: List<&2, Word(8n)>, oh: Nv.Out, om: Nv.Out, +L: Nat,
  hh: {MaskBound(Out.s(oh), L) == True{} : Bool}, hm: {MaskBound(Out.s(om), L) == True{} : Bool}) ->
  {MaskBound(Out.s(Nv.Mat.out(me, ds, o, k, oh, om)), L) == True{} : Bool}:
  match oh om hh hm:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _} hh0 hm0:
      +sn = Nv.Mat.needs(o, sh, sm)
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Fun.out(ds, me, False{}, sn, Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm))), sn,
        fun.out.s(ds, me, False{}, sn, Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm))) : {MaskBound(_, L) == True{} : Bool}
      mat.needs.bound(o, sh, sm, L, hh0, hm0)

def term.out.bound(+sg: Nm.Trie<Nv.Sig>, t: Bk.Term, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>) ->
  {MaskBound(Out.s(Nv.Term.out(sg, t, tn, me, hd, ds)), List.length(&2, Bool, tn)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      +L = List.length(&2, Bool, tn)
      +ov = Nv.Var.out(i, List.get(&2, Bool, tn, i))
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ov)), Out.s(ov), out.leaf.s(ds, me, ov)) : {MaskBound(_, L) == True{} : Bool}
      var.out.bound(i, List.get(&2, Bool, tn, i), tn, {==})
    case Bk.Term.Ref{+j}:
      +L = List.length(&2, Bool, tn)
      +or = Nv.Ref.out(j, Nm.Trie.get(Nv.Sig, j, sg))
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, or)), Out.s(or), out.leaf.s(ds, me, or)) : {MaskBound(_, L) == True{} : Bool}
      ref.out.bound(j, Nm.Trie.get(Nv.Sig, j, sg), L)
    case Bk.Term.Ann{+x, _}:
      +L = List.length(&2, Bool, tn)
      +oa = Nv.Ann.out(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, oa)), Out.s(oa), out.leaf.s(ds, me, oa)) : {MaskBound(_, L) == True{} : Bool}
      ann.out.bound(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), L, term.out.bound(sg, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Let{+q, +v, +f}:
      +L = List.length(&2, Bool, tn)
      +ol = Nv.Let.out(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}))
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ol)), Out.s(ol), out.leaf.s(ds, me, ol)) : {MaskBound(_, L) == True{} : Bool}
      let.out.bound(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}), L,
        term.out.bound(sg, v, tn, None{}, None{}, Nil{}), term.out.bound(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}))
    case Bk.Term.Min{+a, +b}:
      +L = List.length(&2, Bool, tn)
      +om = Nv.Min.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}))
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, om)), Out.s(om), out.leaf.s(ds, me, om)) : {MaskBound(_, L) == True{} : Bool}
      min.out.bound(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}), L,
        term.out.bound(sg, a, tn, None{}, None{}, Nil{}), term.out.bound(sg, b, tn, None{}, None{}, Nil{}))
    case Bk.Term.Lam{+q, +b}:
      +L = List.length(&2, Bool, tn)
      +ds1 = Nv.Pend.some(ds)
      lam.out.bound(me, ds, q, Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(q), ds1), tn}, me, None{}, Nv.Lam.rest(ds1)), L,
        term.out.bound(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(q), ds1), tn}, me, None{}, Nv.Lam.rest(ds1)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd0.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      app.out.bound(me, o, dead, ds,
        Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)),
        Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), tn,
        call.mode.ok(tk, Bool.or(Nv.Me.tree(me), dead), x, tn),
        term.out.bound(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)),
        term.out.bound(sg, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Tup{+q, +a, +b}:
      +L = List.length(&2, Bool, tn)
      +ot = Nv.Tup.out(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}))
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ot)), Out.s(ot), out.leaf.s(ds, me, ot)) : {MaskBound(_, L) == True{} : Bool}
      tup.out.bound(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}), L,
        term.out.bound(sg, a, tn, None{}, None{}, Nil{}), term.out.bound(sg, b, tn, None{}, None{}, Nil{}))
    case Bk.Term.Prj{+h}:
      +L = List.length(&2, Bool, tn)
      prj.out.bound(me, ds, Nv.Term.out(sg, h, tn, me, None{}, Nv.Prj.rest(Nv.Pend.some(ds))), L,
        term.out.bound(sg, h, tn, me, None{}, Nv.Prj.rest(Nv.Pend.some(ds))))
    case Bk.Term.Mat{+k_m, +h, +m}:
      +L = List.length(&2, Bool, tn)
      +ds1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      mat.out.bound(me, ds, o, k_m,
        Nv.Term.out(sg, h, tn, me, None{}, Nv.Mat.hit(o, ds1)),
        Nv.Term.out(sg, m, tn, me, None{}, Nv.Mat.miss(o, ds1)), L,
        term.out.bound(sg, h, tn, me, None{}, Nv.Mat.hit(o, ds1)),
        term.out.bound(sg, m, tn, me, None{}, Nv.Mat.miss(o, ds1)))
    case Bk.Term.Efq{}:
      +L = List.length(&2, Bool, tn)
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Fun.out(ds, me, False{}, Nil{}, Cd0.Code.stuck{})), Nil{},
        fun.out.s(ds, me, False{}, Nil{}, Cd0.Code.stuck{})) : {MaskBound(_, L) == True{} : Bool}
      {==}
    case Bk.Term.Lab{+j}:
      +L = List.length(&2, Bool, tn)
      +ov = Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.lab{j}})
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ov)), Nil{}, out.leaf.s(ds, me, ov)) : {MaskBound(_, L) == True{} : Bool}
      {==}
    case Bk.Term.Rfl{}:
      +L = List.length(&2, Bool, tn)
      +ov = Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.rfl{}})
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ov)), Nil{}, out.leaf.s(ds, me, ov)) : {MaskBound(_, L) == True{} : Bool}
      {==}
    case Bk.Term.Rwt{+e, _, +f}:
      +L = List.length(&2, Bool, tn)
      +or = Nv.Rwt.out(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}))
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, or)), Out.s(or), out.leaf.s(ds, me, or)) : {MaskBound(_, L) == True{} : Bool}
      rwt.out.bound(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), L,
        term.out.bound(sg, e, tn, None{}, None{}, Nil{}), term.out.bound(sg, f, tn, None{}, None{}, Nil{}))
    case Bk.Term.Typ{_}:
      +L = List.length(&2, Bool, tn)
      +ov = Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ov)), Nil{}, out.leaf.s(ds, me, ov)) : {MaskBound(_, L) == True{} : Bool}
      {==}
    case Bk.Term.All{_, _, _}:
      +L = List.length(&2, Bool, tn)
      +ov = Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ov)), Nil{}, out.leaf.s(ds, me, ov)) : {MaskBound(_, L) == True{} : Bool}
      {==}
    case Bk.Term.Sig{_, _, _}:
      +L = List.length(&2, Bool, tn)
      +ov = Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ov)), Nil{}, out.leaf.s(ds, me, ov)) : {MaskBound(_, L) == True{} : Bool}
      {==}
    case Bk.Term.Enu{_}:
      +L = List.length(&2, Bool, tn)
      +ov = Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ov)), Nil{}, out.leaf.s(ds, me, ov)) : {MaskBound(_, L) == True{} : Bool}
      {==}
    case Bk.Term.Eql{_, _, _}:
      +L = List.length(&2, Bool, tn)
      +ov = Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})
      %Equal.sym(List<&2, Bool>, Out.s(Nv.Out.leaf(ds, me, ov)), Nil{}, out.leaf.s(ds, me, ov)) : {MaskBound(_, L) == True{} : Bool}
      {==}

def count_true.one(i: Nat) -> {CountTrue(Nv.Mask.one(i)) == 1n : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      count_true.one(p)

def mask.rank.lt(s: List<&2, Bool>, i: Nat) ->
  {Nat.is_lt(Nv.Mask.rank(s, i), CountTrue(Nv.Mask.or(s, Nv.Mask.one(i)))) == True{} : Bool}:
  match s i:
    case Nil{} +i0:
      %Equal.sym(Nat, CountTrue(Nv.Mask.one(i0)), 1n, count_true.one(i0)) : {Nat.is_lt(0n, _) == True{} : Bool}
      {==}
    case Con{True{}, _} 0n:
      {==}
    case Con{False{}, _} 0n:
      {==}
    case Con{True{}, +xs} 1n+(+p):
      mask.rank.lt(xs, p)
    case Con{False{}, +xs} 1n+(+p):
      mask.rank.lt(xs, p)

def gone.zero.count(a: List<&2, Bool>, b: List<&2, Bool>, e: {Nv.Mask.gone(a, b) == 0n : Nat}) ->
  {CountTrue(Nv.Mask.or(a, b)) == CountTrue(a) : Nat}:
  match a b e:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{+b0, +ys} e0:
      K.ff({CountTrue(Con{b0, ys}) == 0n : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n, 0n, e0))
    case Con{_, _} Nil{} _:
      {==}
    case Con{False{}, +xs} Con{True{}, +ys} e0:
      K.ff({1n+CountTrue(Nv.Mask.or(xs, ys)) == CountTrue(xs) : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+Nv.Mask.gone(xs, ys), 0n, e0))
    case Con{True{}, +xs} Con{_, +ys} e0:
      Equal.cong(Nat, Nat, z => 1n+z, CountTrue(Nv.Mask.or(xs, ys)), CountTrue(xs), gone.zero.count(xs, ys, e0))
    case Con{False{}, +xs} Con{False{}, +ys} e0:
      gone.zero.count(xs, ys, e0)

def BadList(k: Nat, s: Fa.Sym) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+p:
      match s:
        case Fa.Sym.list{_, a, b}:
          K.P2({a == BadSym() : Fa.Sym}, BadList(p, b))
        case Fa.Sym.atom{_}:
          Empty

def AllAtomsLt(xs: List<&2, Cd0.Atom>, +m: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Cd0.Atom.loc{i}, rest}:
      Nat.is_lt(i, m) && AllAtomsLt(rest, m)
    case Con{_, _}:
      False{}

def all_atoms_lt.mono(xs: List<&2, Cd0.Atom>, +m1: Nat, +m2: Nat, +hle: Le(m1, m2),
  h: {AllAtomsLt(xs, m1) == True{} : Bool}) -> {AllAtomsLt(xs, m2) == True{} : Bool}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{Cd0.Atom.loc{+i}, +rest} +h0:
      K.and.i(Nat.is_lt(i, m2), AllAtomsLt(rest, m2),
        K.lt.le.lt(i, m1, m2, K.and.l(Nat.is_lt(i, m1), AllAtomsLt(rest, m1), h0), hle),
        all_atoms_lt.mono(rest, m1, m2, hle, K.and.r(Nat.is_lt(i, m1), AllAtomsLt(rest, m1), h0)))
    case Con{Cd0.Atom.lab{_}, _} hf:
      hf
    case Con{Cd0.Atom.rfl{}, _} hf:
      hf
    case Con{Cd0.Atom.opq{}, _} hf:
      hf
    case Con{Cd0.Atom.nil{}, _} hf:
      hf
    case Con{Cd0.Atom.glo{_}, _} hf:
      hf
    case Con{Cd0.Atom.bad{}, _} hf:
      hf

def AllBadAtoms(xs: List<&2, Cd0.Atom>, +env: Fa.Env()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{a, rest}:
      K.P2({Fa.Env.sym(env, a) == BadSym() : Fa.Sym}, AllBadAtoms(rest, env))

def all_bad_atoms.push(xs: List<&2, Cd0.Atom>, +env: Fa.Env(), +x: Fa.Sym, +m: Nat,
  +elen: {EnvLen(env) == m : Nat},
  hxs: AllBadAtoms(xs, env),
  hlt: {AllAtomsLt(xs, m) == True{} : Bool}) ->
  AllBadAtoms(xs, Fa.Env.push(env, x)):
  match xs hxs hlt:
    case Nil{} _ _:
      Unit{}
    case Con{Cd0.Atom.loc{+i}, +rest} Tuple{ea, hr} +h0:
      +hi : {Nat.is_lt(i, EnvLen(env)) == True{} : Bool} =
        (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(i, _) == True{} : Bool}; K.and.l(Nat.is_lt(i, m), AllAtomsLt(rest, m), h0))
      (Equal.trans(Fa.Sym, EnvAt(Fa.Env.push(env, x), i), EnvAt(env, i), BadSym(), env.at.old(env, x, i, hi), ea),
       all_bad_atoms.push(rest, env, x, m, elen, hr, K.and.r(Nat.is_lt(i, m), AllAtomsLt(rest, m), h0)))
    case Con{Cd0.Atom.lab{+j}, +rest} _ hf:
      K.ff(AllBadAtoms(Con{Cd0.Atom.lab{j}, rest}, Fa.Env.push(env, x)), hf)
    case Con{Cd0.Atom.rfl{}, +rest} _ hf:
      K.ff(AllBadAtoms(Con{Cd0.Atom.rfl{}, rest}, Fa.Env.push(env, x)), hf)
    case Con{Cd0.Atom.opq{}, +rest} _ hf:
      K.ff(AllBadAtoms(Con{Cd0.Atom.opq{}, rest}, Fa.Env.push(env, x)), hf)
    case Con{Cd0.Atom.nil{}, +rest} _ hf:
      K.ff(AllBadAtoms(Con{Cd0.Atom.nil{}, rest}, Fa.Env.push(env, x)), hf)
    case Con{Cd0.Atom.glo{+j}, +rest} _ hf:
      K.ff(AllBadAtoms(Con{Cd0.Atom.glo{j}, rest}, Fa.Env.push(env, x)), hf)
    case Con{Cd0.Atom.bad{}, +rest} _ hf:
      K.ff(AllBadAtoms(Con{Cd0.Atom.bad{}, rest}, Fa.Env.push(env, x)), hf)

def Ops.ops(o: Nv.Ops) -> List<&2, Nv.Op>:
  match o:
    case Nv.Ops{ops, _, _}:
      ops

def Ops.a(o: Nv.Ops) -> Cd0.Atom:
  match o:
    case Nv.Ops{_, a, _}:
      a

def Ops.n(o: Nv.Ops) -> Nat:
  match o:
    case Nv.Ops{_, _, n}:
      n

def OpsCont(ops: List<&2, Nv.Op>, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +env0: Fa.Env(), +n0: Nat, +bs0: List<&2, Fl.Block>, +u0: Nat, +env: Fa.Env(), +n: Nat) -> Type:
  @+c: Cd0.Code ->
    FlatRefOk(Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs0, u0), sg, Nt.Home.def{s, k0}, u0) ->
    FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Ops.code(ops, c)), Fa.Place{Nt.Home.def{s, k0}, ns}, env0, n0, bs0, u0), sg, Nt.Home.def{s, k0}, u0)

def ops_cont.open(+a: Cd0.Atom, +ops: List<&2, Nv.Op>, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +env0: Fa.Env(), +n0: Nat, +bs0: List<&2, Fl.Block>, +u0: Nat, +env: Fa.Env(), +n: Nat,
  +i_l: Nat, +x: Fa.Sym, +y: Fa.Sym,
  ea: {Fa.Env.sym(env, a) == Fa.Sym.list{i_l, x, y} : Fa.Sym},
  h: OpsCont(ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n)) ->
  OpsCont(Con{Nv.Op.open{a}, ops}, fd, s, k0, ns, sg, env0, n0, bs0, u0, Fa.Env.push(Fa.Env.push(env, x), y), n):
  +c => hc =>
    +h1 : FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Cd0.Code.open{a, c}), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs0, u0), sg, Nt.Home.def{s, k0}, u0) =
      (%Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{a, c}), Cd0.Code.open{a, Who.Code.with(fd, c)}, code.with.open(fd, a, c)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs0, u0), sg, Nt.Home.def{s, k0}, u0);
       %Equal.sym(Fa.Sym, Fa.Env.sym(env, a), Fa.Sym.list{i_l, x, y}, ea) :
        FlatRefOk(Fa.Flat.open(_, n, s1 => s2 => n2 => Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, Fa.Env.push(Fa.Env.push(env, s1), s2), n2, bs0, u0)), sg, Nt.Home.def{s, k0}, u0);
       hc)
    h(Cd0.Code.open{a, c}, h1)

def ops_cont.con(+a: Cd0.Atom, +b: Cd0.Atom, +ops: List<&2, Nv.Op>, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +env0: Fa.Env(), +n0: Nat, +bs0: List<&2, Fl.Block>, +u0: Nat, +env: Fa.Env(), +n: Nat,
  hsa: {SymRefOk(Fa.Env.sym(env, a), sg, Nt.Home.def{s, k0}, u0) == True{} : Bool},
  hsb: {SymRefOk(Fa.Env.sym(env, b), sg, Nt.Home.def{s, k0}, u0) == True{} : Bool},
  h: OpsCont(ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n)) ->
  OpsCont(Con{Nv.Op.con{a, b}, ops}, fd, s, k0, ns, sg, env0, n0, bs0, u0, Fa.Env.push(env, Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)}), 1n+n):
  +c => hc =>
    +own_h : Nt.Home = Nt.Home.def{s, k0}
    +ha = sym.at.ref_ok(Fa.Env.sym(env, a), sg, own_h, u0, hsa)
    +hb = sym.at.ref_ok(Fa.Env.sym(env, b), sg, own_h, u0, hsb)
    +h1 : FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Cd0.Code.con{a, b, c}), Fa.Place{own_h, ns}, env, n, bs0, u0), sg, own_h, u0) =
      (%Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.con{a, b, c}), Cd0.Code.con{a, b, Who.Code.with(fd, c)}, code.with.con(fd, a, b, c)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env, n, bs0, u0), sg, own_h, u0);
       flat.with.ref_ok(Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{own_h, ns}, Fa.Env.push(env, Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)}), 1n+n, bs0, u0),
         d => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, d}, sg, own_h, u0, hc,
         +d => +u2 => +hle => hd =>
           K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2) && FlAtomRefOk(Fa.Atom.flat(env, b), sg, own_h, u2), FlCodeRefOk(d, sg, own_h, u2),
             K.and.i(FlAtomRefOk(Fa.Atom.flat(env, a), sg, own_h, u2), FlAtomRefOk(Fa.Atom.flat(env, b), sg, own_h, u2),
               fl.atom.ref_ok.mono(Fa.Atom.flat(env, a), sg, own_h, u0, u2, hle, ha),
               fl.atom.ref_ok.mono(Fa.Atom.flat(env, b), sg, own_h, u0, u2, hle, hb)), hd)))
    h(Cd0.Code.con{a, b, c}, h1)

def bad_list.uncons(k: Nat, s: Fa.Sym, h: BadList(1n+k, s), -P: Type,
  cont: @+i: Nat -> @+a: Fa.Sym -> @+b: Fa.Sym -> {s == Fa.Sym.list{i, a, b} : Fa.Sym} -> {a == BadSym() : Fa.Sym} -> BadList(k, b) -> P) -> P:
  match s h:
    case Fa.Sym.list{+i, +a, +b} Tuple{ea, hb}:
      cont(i, a, b, {==}, ea, hb)
    case Fa.Sym.atom{_} e:
      Empty.absurd(P, e)

def env.len.push2(+env: Fa.Env(), +x: Fa.Sym, +y: Fa.Sym, +m: Nat, elen: {EnvLen(env) == m : Nat}) ->
  {EnvLen(Fa.Env.push(Fa.Env.push(env, x), y)) == 2n+m : Nat}:
  Equal.trans(Nat, EnvLen(Fa.Env.push(Fa.Env.push(env, x), y)), 1n+EnvLen(Fa.Env.push(env, x)), 2n+m,
    env.len.push(Fa.Env.push(env, x), y),
    Equal.cong(Nat, Nat, z => 1n+z, EnvLen(Fa.Env.push(env, x)), 1n+m,
      Equal.trans(Nat, EnvLen(Fa.Env.push(env, x)), 1n+EnvLen(env), 1n+m, env.len.push(env, x), Equal.cong(Nat, Nat, z => 1n+z, EnvLen(env), m, elen))))

def ops.entry.bad(p: Nat, k: Nat, +e_atom: Cd0.Atom, +e_sym: Fa.Sym, +m: Nat, +ops: List<&2, Nv.Op>,
  +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +env0: Fa.Env(), +n0: Nat, +bs0: List<&2, Fl.Block>, +u0: Nat, +env: Fa.Env(), +n: Nat,
  hlt: {Nat.is_lt(p, k) == True{} : Bool},
  hbl: BadList(k, e_sym),
  +ee: {Fa.Env.sym(env, e_atom) == e_sym : Fa.Sym},
  +elen: {EnvLen(env) == m : Nat},
  +hm3: Le(3n, m),
  +e0: {EnvAt(env, 0n) == EnvAt(env0, 0n) : Fa.Sym},
  +e1: {EnvAt(env, 1n) == EnvAt(env0, 1n) : Fa.Sym},
  +e2: {EnvAt(env, 2n) == EnvAt(env0, 2n) : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u0),
  +hse: {SymRefOk(e_sym, sg, Nt.Home.def{s, k0}, u0) == True{} : Bool},
  hops: OpsCont(ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n),
  -P: Type,
  cont: @+env2: Fa.Env() ->
    {EnvLen(env2) == Ops.n(Nv.Ops.entry(p, e_atom, m, ops)) : Nat} ->
    Le(3n, Ops.n(Nv.Ops.entry(p, e_atom, m, ops))) ->
    {Fa.Env.sym(env2, Ops.a(Nv.Ops.entry(p, e_atom, m, ops))) == BadSym() : Fa.Sym} ->
    {EnvAt(env2, 0n) == EnvAt(env0, 0n) : Fa.Sym} ->
    {EnvAt(env2, 1n) == EnvAt(env0, 1n) : Fa.Sym} ->
    {EnvAt(env2, 2n) == EnvAt(env0, 2n) : Fa.Sym} ->
    EnvRefOk(env2, sg, Nt.Home.def{s, k0}, u0) ->
    OpsCont(Ops.ops(Nv.Ops.entry(p, e_atom, m, ops)), fd, s, k0, ns, sg, env0, n0, bs0, u0, env2, n) -> P) -> P:
  match p k hlt hbl:
    case +p0 0n hf _:
      lt.zero.absurd(P, p0, hf)
    case 0n 1n+(+k2) _ hbl0:
      bad_list.uncons(k2, e_sym, hbl0, P, +i_l => +a => +b => +esl => ea => _ =>
        +own_h : Nt.Home = Nt.Home.def{s, k0}
        +hse2 : {SymRefOk(Fa.Sym.list{i_l, a, b}, sg, own_h, u0) == True{} : Bool} =
          (%esl : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; hse)
        +ha_ok = K.and.l(SymRefOk(a, sg, own_h, u0), SymRefOk(b, sg, own_h, u0), hse2)
        +hb_ok = K.and.r(SymRefOk(a, sg, own_h, u0), SymRefOk(b, sg, own_h, u0), hse2)
        +env2 = Fa.Env.push(Fa.Env.push(env, a), b)
        +henv2 = La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, Fa.Env.push(env, a), b, hb_ok,
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env, a, ha_ok, henv))
        +hlt0 : {Nat.is_lt(0n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(0n, _) == True{} : Bool}; K.lt.le.lt(0n, 3n, m, {==}, hm3))
        +hlt1 : {Nat.is_lt(1n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(1n, _) == True{} : Bool}; K.lt.le.lt(1n, 3n, m, {==}, hm3))
        +hlt2 : {Nat.is_lt(2n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(2n, _) == True{} : Bool}; K.lt.le.lt(2n, 3n, m, {==}, hm3))
        +ex : {EnvAt(env2, m) == BadSym() : Fa.Sym} =
          Equal.trans(Fa.Sym, EnvAt(env2, m), a, BadSym(),
            (%elen : {EnvAt(env2, _) == a : Fa.Sym}; env.at.push2.fst(env, a, b)), ea)
        cont(env2, env.len.push2(env, a, b, m, elen), K.le.succ(3n, 1n+m, K.le.succ(3n, m, hm3)), ex,
          Equal.trans(Fa.Sym, EnvAt(env2, 0n), EnvAt(env, 0n), EnvAt(env0, 0n), env.at.push2.old(env, a, b, 0n, hlt0), e0),
          Equal.trans(Fa.Sym, EnvAt(env2, 1n), EnvAt(env, 1n), EnvAt(env0, 1n), env.at.push2.old(env, a, b, 1n, hlt1), e1),
          Equal.trans(Fa.Sym, EnvAt(env2, 2n), EnvAt(env, 2n), EnvAt(env0, 2n), env.at.push2.old(env, a, b, 2n, hlt2), e2),
          henv2,
          ops_cont.open(e_atom, ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n, i_l, a, b,
            Equal.trans(Fa.Sym, Fa.Env.sym(env, e_atom), e_sym, Fa.Sym.list{i_l, a, b}, ee, esl), hops)))
    case 1n+(+q) 1n+(+k2) hlt0 hbl0:
      bad_list.uncons(k2, e_sym, hbl0, P, +i_l => +a => +b => +esl => _ => hbl2 =>
        +own_h : Nt.Home = Nt.Home.def{s, k0}
        +hse2 : {SymRefOk(Fa.Sym.list{i_l, a, b}, sg, own_h, u0) == True{} : Bool} =
          (%esl : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; hse)
        +ha_ok = K.and.l(SymRefOk(a, sg, own_h, u0), SymRefOk(b, sg, own_h, u0), hse2)
        +hb_ok = K.and.r(SymRefOk(a, sg, own_h, u0), SymRefOk(b, sg, own_h, u0), hse2)
        +env2 = Fa.Env.push(Fa.Env.push(env, a), b)
        +henv2 = La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, Fa.Env.push(env, a), b, hb_ok,
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env, a, ha_ok, henv))
        +hlt0_0 : {Nat.is_lt(0n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(0n, _) == True{} : Bool}; K.lt.le.lt(0n, 3n, m, {==}, hm3))
        +hlt1_0 : {Nat.is_lt(1n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(1n, _) == True{} : Bool}; K.lt.le.lt(1n, 3n, m, {==}, hm3))
        +hlt2_0 : {Nat.is_lt(2n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(2n, _) == True{} : Bool}; K.lt.le.lt(2n, 3n, m, {==}, hm3))
        +eb : {EnvAt(env2, 1n+m) == b : Fa.Sym} =
          (%elen : {EnvAt(env2, 1n+_) == b : Fa.Sym}; env.at.push2.snd(env, a, b))
        ops.entry.bad(q, k2, Cd0.Atom.loc{1n+m}, b, 2n+m, Con{Nv.Op.open{e_atom}, ops}, fd, s, k0, ns, sg, env0, n0, bs0, u0, env2, n,
          hlt0, hbl2, eb, env.len.push2(env, a, b, m, elen), K.le.succ(3n, 1n+m, K.le.succ(3n, m, hm3)),
          Equal.trans(Fa.Sym, EnvAt(env2, 0n), EnvAt(env, 0n), EnvAt(env0, 0n), env.at.push2.old(env, a, b, 0n, hlt0_0), e0),
          Equal.trans(Fa.Sym, EnvAt(env2, 1n), EnvAt(env, 1n), EnvAt(env0, 1n), env.at.push2.old(env, a, b, 1n, hlt1_0), e1),
          Equal.trans(Fa.Sym, EnvAt(env2, 2n), EnvAt(env, 2n), EnvAt(env0, 2n), env.at.push2.old(env, a, b, 2n, hlt2_0), e2),
          henv2, hb_ok,
          ops_cont.open(e_atom, ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n, i_l, a, b,
            Equal.trans(Fa.Sym, Fa.Env.sym(env, e_atom), e_sym, Fa.Sym.list{i_l, a, b}, ee, esl), hops),
          P, cont))

def ops.rebuild.bad(xs: List<&2, Cd0.Atom>, +b_atom: Cd0.Atom, +b_sym: Fa.Sym, +k: Nat, +m: Nat, +ops: List<&2, Nv.Op>,
  +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +env0: Fa.Env(), +n0: Nat, +bs0: List<&2, Fl.Block>, +u0: Nat, +env: Fa.Env(), +n: Nat, +keep_i: Nat,
  hxs: AllBadAtoms(xs, env),
  hlt_xs: {AllAtomsLt(xs, m) == True{} : Bool},
  hbl: BadList(k, b_sym),
  +eb: {Fa.Env.sym(env, b_atom) == b_sym : Fa.Sym},
  +hsb: {SymRefOk(b_sym, sg, Nt.Home.def{s, k0}, u0) == True{} : Bool},
  +elen: {EnvLen(env) == m : Nat},
  +hkeep_lt: {Nat.is_lt(keep_i, m) == True{} : Bool},
  +h2_lt: {Nat.is_lt(2n, m) == True{} : Bool},
  +ekeep: {EnvAt(env, keep_i) == EnvAt(env0, keep_i) : Fa.Sym},
  +e2: {EnvAt(env, 2n) == EnvAt(env0, 2n) : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u0),
  hops: OpsCont(ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n),
  -P: Type,
  cont: @+env2: Fa.Env() -> @+n2: Nat ->
    BadList(Nat.add(List.length(&2, Cd0.Atom, xs), k), Fa.Env.sym(env2, Ops.a(Nv.Ops.rebuild(xs, b_atom, m, ops)))) ->
    {EnvAt(env2, keep_i) == EnvAt(env0, keep_i) : Fa.Sym} ->
    {EnvAt(env2, 2n) == EnvAt(env0, 2n) : Fa.Sym} ->
    EnvRefOk(env2, sg, Nt.Home.def{s, k0}, u0) ->
    OpsCont(Ops.ops(Nv.Ops.rebuild(xs, b_atom, m, ops)), fd, s, k0, ns, sg, env0, n0, bs0, u0, env2, n2) -> P) -> P:
  match xs hxs hlt_xs:
    case Nil{} _ _:
      +hbl2 : BadList(k, Fa.Env.sym(env, b_atom)) =
        (%Equal.sym(Fa.Sym, Fa.Env.sym(env, b_atom), b_sym, eb) : BadList(k, _); hbl)
      cont(env, n, hbl2, ekeep, e2, henv, hops)
    case Con{Cd0.Atom.loc{+xi}, +rest} Tuple{+ex, hrest} +hl0:
      +x_atom : Cd0.Atom = Cd0.Atom.loc{xi}
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +hx_ok : {SymRefOk(Fa.Env.sym(env, x_atom), sg, own_h, u0) == True{} : Bool} =
        (%Equal.sym(Fa.Sym, Fa.Env.sym(env, x_atom), BadSym(), ex) : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; {==})
      +hb_ok : {SymRefOk(Fa.Env.sym(env, b_atom), sg, own_h, u0) == True{} : Bool} =
        (%Equal.sym(Fa.Sym, Fa.Env.sym(env, b_atom), b_sym, eb) : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; hsb)
      +new_sym : Fa.Sym = Fa.Sym.list{n, Fa.Env.sym(env, x_atom), Fa.Env.sym(env, b_atom)}
      +hnew_ok : {SymRefOk(new_sym, sg, own_h, u0) == True{} : Bool} =
        K.and.i(SymRefOk(Fa.Env.sym(env, x_atom), sg, own_h, u0), SymRefOk(Fa.Env.sym(env, b_atom), sg, own_h, u0), hx_ok, hb_ok)
      +env2 = Fa.Env.push(env, new_sym)
      +henv2 = La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env, new_sym, hnew_ok, henv)
      +elen2 : {EnvLen(env2) == 1n+m : Nat} =
        Equal.trans(Nat, EnvLen(env2), 1n+EnvLen(env), 1n+m, env.len.push(env, new_sym), Equal.cong(Nat, Nat, z => 1n+z, EnvLen(env), m, elen))
      +eb2 : {EnvAt(env2, m) == new_sym : Fa.Sym} =
        (%elen : {EnvAt(env2, _) == new_sym : Fa.Sym}; env.at.push(env, new_sym))
      +hbl2 : BadList(1n+k, new_sym) =
        (ex, (%Equal.sym(Fa.Sym, Fa.Env.sym(env, b_atom), b_sym, eb) : BadList(k, _); hbl))
      +hrest_lt : {AllAtomsLt(rest, m) == True{} : Bool} = K.and.r(Nat.is_lt(xi, m), AllAtomsLt(rest, m), hl0)
      +hkl : {Nat.is_lt(keep_i, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(keep_i, _) == True{} : Bool}; hkeep_lt)
      +h2l : {Nat.is_lt(2n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(2n, _) == True{} : Bool}; h2_lt)
      ops.rebuild.bad(rest, Cd0.Atom.loc{m}, new_sym, 1n+k, 1n+m, Con{Nv.Op.con{x_atom, b_atom}, ops},
        fd, s, k0, ns, sg, env0, n0, bs0, u0, env2, 1n+n, keep_i,
        all_bad_atoms.push(rest, env, new_sym, m, elen, hrest, hrest_lt),
        all_atoms_lt.mono(rest, m, 1n+m, K.le.succ(m, m, K.le.refl(m)), hrest_lt),
        hbl2, eb2, hnew_ok, elen2,
        K.lt.le.lt(keep_i, m, 1n+m, hkeep_lt, K.le.succ(m, m, K.le.refl(m))),
        K.lt.le.lt(2n, m, 1n+m, h2_lt, K.le.succ(m, m, K.le.refl(m))),
        Equal.trans(Fa.Sym, EnvAt(env2, keep_i), EnvAt(env, keep_i), EnvAt(env0, keep_i), env.at.old(env, new_sym, keep_i, hkl), ekeep),
        Equal.trans(Fa.Sym, EnvAt(env2, 2n), EnvAt(env, 2n), EnvAt(env0, 2n), env.at.old(env, new_sym, 2n, h2l), e2),
        henv2,
        ops_cont.con(x_atom, b_atom, ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n, hx_ok, hb_ok, hops),
        P,
        +env3 => +n3 => hbl3 => ek3 => e23 => henv3 => hc3 =>
          cont(env3, n3, (%K.add.succ(List.length(&2, Cd0.Atom, rest), k) : BadList(_, Fa.Env.sym(env3, Ops.a(Nv.Ops.rebuild(rest, Cd0.Atom.loc{m}, 1n+m, Con{Nv.Op.con{x_atom, b_atom}, ops})))); hbl3), ek3, e23, henv3, hc3))
    case Con{Cd0.Atom.lab{_}, _} _ hf:
      K.ff(P, hf)
    case Con{Cd0.Atom.rfl{}, _} _ hf:
      K.ff(P, hf)
    case Con{Cd0.Atom.opq{}, _} _ hf:
      K.ff(P, hf)
    case Con{Cd0.Atom.nil{}, _} _ hf:
      K.ff(P, hf)
    case Con{Cd0.Atom.glo{_}, _} _ hf:
      K.ff(P, hf)
    case Con{Cd0.Atom.bad{}, _} _ hf:
      K.ff(P, hf)

def succ.ne.zero(-G: Type, n: Nat, e: {1n+n == 0n : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+n, 0n, e))

def nat.pred.eq(+a: Nat, +b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, z => nat.pred(z), 1n+a, 1n+b, e)

def ops.trim.go.bad(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, +e_atom: Cd0.Atom, +e_sym: Fa.Sym, +m: Nat,
  +ops: List<&2, Nv.Op>, +xs: List<&2, Cd0.Atom>,
  +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +env0: Fa.Env(), +n0: Nat, +bs0: List<&2, Fl.Block>, +u0: Nat, +env: Fa.Env(), +n: Nat, +keep_i: Nat,
  hr: {r == Nv.Mask.gone(a, b) : Nat},
  hbl: BadList(CountTrue(Nv.Mask.or(a, b)), e_sym),
  +ee: {Fa.Env.sym(env, e_atom) == e_sym : Fa.Sym},
  +hse: {SymRefOk(e_sym, sg, Nt.Home.def{s, k0}, u0) == True{} : Bool},
  hxs: AllBadAtoms(xs, env),
  +hlt_xs: {AllAtomsLt(xs, m) == True{} : Bool},
  +elen: {EnvLen(env) == m : Nat},
  +hkeep_lt: {Nat.is_lt(keep_i, m) == True{} : Bool},
  +h2_lt: {Nat.is_lt(2n, m) == True{} : Bool},
  +ekeep: {EnvAt(env, keep_i) == EnvAt(env0, keep_i) : Fa.Sym},
  +e2: {EnvAt(env, 2n) == EnvAt(env0, 2n) : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u0),
  hops: OpsCont(ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n),
  -P: Type,
  cont: @+env2: Fa.Env() -> @+n2: Nat ->
    BadList(Nat.add(List.length(&2, Cd0.Atom, xs), CountTrue(a)), Fa.Env.sym(env2, Ops.a(Nv.Ops.trim.go(a, b, r, e_atom, m, ops, xs)))) ->
    {EnvAt(env2, keep_i) == EnvAt(env0, keep_i) : Fa.Sym} ->
    {EnvAt(env2, 2n) == EnvAt(env0, 2n) : Fa.Sym} ->
    EnvRefOk(env2, sg, Nt.Home.def{s, k0}, u0) ->
    OpsCont(Ops.ops(Nv.Ops.trim.go(a, b, r, e_atom, m, ops, xs)), fd, s, k0, ns, sg, env0, n0, bs0, u0, env2, n2) -> P) -> P:
  match a b r hr hbl:
    case +a0 +b0 0n hr0 hbl0:
      +ec : {CountTrue(Nv.Mask.or(a0, b0)) == CountTrue(a0) : Nat} =
        gone.zero.count(a0, b0, Equal.sym(Nat, 0n, Nv.Mask.gone(a0, b0), hr0))
      +hbl1 : BadList(CountTrue(a0), e_sym) = (%ec : BadList(_, e_sym); hbl0)
      ops.rebuild.bad(xs, e_atom, e_sym, CountTrue(a0), m, ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n, keep_i,
        hxs, hlt_xs, hbl1, ee, hse, elen, hkeep_lt, h2_lt, ekeep, e2, henv, hops, P, cont)
    case Nil{} _ 1n+_ _ _:
      ops.rebuild.bad(xs, Cd0.Atom.nil{}, Fa.Sym.imm(Fl.Val.nil{}), 0n, m, ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n, keep_i,
        hxs, hlt_xs, Unit{}, {==}, {==}, elen, hkeep_lt, h2_lt, ekeep, e2, henv, hops, P, cont)
    case Con{True{}, _} Nil{} 1n+(+r2) hr0 _:
      succ.ne.zero(P, r2, hr0)
    case Con{True{}, +a2} Con{_, +b2} 1n+(+r2) hr0 hbl0:
      bad_list.uncons(CountTrue(Nv.Mask.or(a2, b2)), e_sym, hbl0, P, +i_l => +x_s => +y_s => +esl => ex_s => hbl2 =>
        +own_h : Nt.Home = Nt.Home.def{s, k0}
        +hse2 : {SymRefOk(Fa.Sym.list{i_l, x_s, y_s}, sg, own_h, u0) == True{} : Bool} =
          (%esl : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; hse)
        +hx_ok = K.and.l(SymRefOk(x_s, sg, own_h, u0), SymRefOk(y_s, sg, own_h, u0), hse2)
        +hy_ok = K.and.r(SymRefOk(x_s, sg, own_h, u0), SymRefOk(y_s, sg, own_h, u0), hse2)
        +env1 = Fa.Env.push(env, x_s)
        +env2 = Fa.Env.push(env1, y_s)
        +henv2 = La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env1, y_s, hy_ok,
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env, x_s, hx_ok, henv))
        +elen1 : {EnvLen(env1) == 1n+m : Nat} =
          Equal.trans(Nat, EnvLen(env1), 1n+EnvLen(env), 1n+m, env.len.push(env, x_s), Equal.cong(Nat, Nat, z => 1n+z, EnvLen(env), m, elen))
        +elen2 = env.len.push2(env, x_s, y_s, m, elen)
        +hxs1 = all_bad_atoms.push(xs, env, x_s, m, elen, hxs, hlt_xs)
        +hxs2 = all_bad_atoms.push(xs, env1, y_s, 1n+m, elen1, hxs1, all_atoms_lt.mono(xs, m, 1n+m, K.le.succ(m, m, K.le.refl(m)), hlt_xs))
        +ex_m : {EnvAt(env2, m) == BadSym() : Fa.Sym} =
          Equal.trans(Fa.Sym, EnvAt(env2, m), x_s, BadSym(), (%elen : {EnvAt(env2, _) == x_s : Fa.Sym}; env.at.push2.fst(env, x_s, y_s)), ex_s)
        +ey_m : {EnvAt(env2, 1n+m) == y_s : Fa.Sym} =
          (%elen : {EnvAt(env2, 1n+_) == y_s : Fa.Sym}; env.at.push2.snd(env, x_s, y_s))
        +hm_step = K.le.succ(m, 1n+m, K.le.succ(m, m, K.le.refl(m)))
        +hkl : {Nat.is_lt(keep_i, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(keep_i, _) == True{} : Bool}; hkeep_lt)
        +h2l : {Nat.is_lt(2n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(2n, _) == True{} : Bool}; h2_lt)
        ops.trim.go.bad(a2, b2, 1n+r2, Cd0.Atom.loc{1n+m}, y_s, 2n+m, Con{Nv.Op.open{e_atom}, ops}, Con{Cd0.Atom.loc{m}, xs},
          fd, s, k0, ns, sg, env0, n0, bs0, u0, env2, n, keep_i,
          hr0, hbl2, ey_m, hy_ok, (ex_m, hxs2),
          K.and.i(Nat.is_lt(m, 2n+m), AllAtomsLt(xs, 2n+m), K.le.lt(m, 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m))), all_atoms_lt.mono(xs, m, 2n+m, hm_step, hlt_xs)),
          elen2, K.lt.le.lt(keep_i, m, 2n+m, hkeep_lt, hm_step), K.lt.le.lt(2n, m, 2n+m, h2_lt, hm_step),
          Equal.trans(Fa.Sym, EnvAt(env2, keep_i), EnvAt(env, keep_i), EnvAt(env0, keep_i), env.at.push2.old(env, x_s, y_s, keep_i, hkl), ekeep),
          Equal.trans(Fa.Sym, EnvAt(env2, 2n), EnvAt(env, 2n), EnvAt(env0, 2n), env.at.push2.old(env, x_s, y_s, 2n, h2l), e2),
          henv2,
          ops_cont.open(e_atom, ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n, i_l, x_s, y_s,
            Equal.trans(Fa.Sym, Fa.Env.sym(env, e_atom), e_sym, Fa.Sym.list{i_l, x_s, y_s}, ee, esl), hops),
          P,
          +env3 => +n3 => hbl3 => ek3 => e23 => henv3 => hc3 =>
            cont(env3, n3, (%Equal.sym(Nat, Nat.add(List.length(&2, Cd0.Atom, xs), 1n+CountTrue(a2)), 1n+Nat.add(List.length(&2, Cd0.Atom, xs), CountTrue(a2)), K.add.succ(List.length(&2, Cd0.Atom, xs), CountTrue(a2))) : BadList(_, Fa.Env.sym(env3, Ops.a(Nv.Ops.trim.go(a2, b2, 1n+r2, Cd0.Atom.loc{1n+m}, 2n+m, Con{Nv.Op.open{e_atom}, ops}, Con{Cd0.Atom.loc{m}, xs})))); hbl3), ek3, e23, henv3, hc3)))
    case Con{False{}, +a2} Con{True{}, +b2} 1n+(+r2) hr0 hbl0:
      bad_list.uncons(CountTrue(Nv.Mask.or(a2, b2)), e_sym, hbl0, P, +i_l => +x_s => +y_s => +esl => _ => hbl2 =>
        +own_h : Nt.Home = Nt.Home.def{s, k0}
        +hse2 : {SymRefOk(Fa.Sym.list{i_l, x_s, y_s}, sg, own_h, u0) == True{} : Bool} =
          (%esl : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; hse)
        +hx_ok = K.and.l(SymRefOk(x_s, sg, own_h, u0), SymRefOk(y_s, sg, own_h, u0), hse2)
        +hy_ok = K.and.r(SymRefOk(x_s, sg, own_h, u0), SymRefOk(y_s, sg, own_h, u0), hse2)
        +env1 = Fa.Env.push(env, x_s)
        +env2 = Fa.Env.push(env1, y_s)
        +henv2 = La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env1, y_s, hy_ok,
          La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env, x_s, hx_ok, henv))
        +elen1 : {EnvLen(env1) == 1n+m : Nat} =
          Equal.trans(Nat, EnvLen(env1), 1n+EnvLen(env), 1n+m, env.len.push(env, x_s), Equal.cong(Nat, Nat, z => 1n+z, EnvLen(env), m, elen))
        +elen2 = env.len.push2(env, x_s, y_s, m, elen)
        +hxs1 = all_bad_atoms.push(xs, env, x_s, m, elen, hxs, hlt_xs)
        +hxs2 = all_bad_atoms.push(xs, env1, y_s, 1n+m, elen1, hxs1, all_atoms_lt.mono(xs, m, 1n+m, K.le.succ(m, m, K.le.refl(m)), hlt_xs))
        +ey_m : {EnvAt(env2, 1n+m) == y_s : Fa.Sym} =
          (%elen : {EnvAt(env2, 1n+_) == y_s : Fa.Sym}; env.at.push2.snd(env, x_s, y_s))
        +hm_step = K.le.succ(m, 1n+m, K.le.succ(m, m, K.le.refl(m)))
        +hkl : {Nat.is_lt(keep_i, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(keep_i, _) == True{} : Bool}; hkeep_lt)
        +h2l : {Nat.is_lt(2n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), m, elen) : {Nat.is_lt(2n, _) == True{} : Bool}; h2_lt)
        ops.trim.go.bad(a2, b2, r2, Cd0.Atom.loc{1n+m}, y_s, 2n+m, Con{Nv.Op.open{e_atom}, ops}, xs,
          fd, s, k0, ns, sg, env0, n0, bs0, u0, env2, n, keep_i,
          nat.pred.eq(r2, Nv.Mask.gone(a2, b2), hr0), hbl2, ey_m, hy_ok, hxs2,
          all_atoms_lt.mono(xs, m, 2n+m, hm_step, hlt_xs),
          elen2, K.lt.le.lt(keep_i, m, 2n+m, hkeep_lt, hm_step), K.lt.le.lt(2n, m, 2n+m, h2_lt, hm_step),
          Equal.trans(Fa.Sym, EnvAt(env2, keep_i), EnvAt(env, keep_i), EnvAt(env0, keep_i), env.at.push2.old(env, x_s, y_s, keep_i, hkl), ekeep),
          Equal.trans(Fa.Sym, EnvAt(env2, 2n), EnvAt(env, 2n), EnvAt(env0, 2n), env.at.push2.old(env, x_s, y_s, 2n, h2l), e2),
          henv2,
          ops_cont.open(e_atom, ops, fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n, i_l, x_s, y_s,
            Equal.trans(Fa.Sym, Fa.Env.sym(env, e_atom), e_sym, Fa.Sym.list{i_l, x_s, y_s}, ee, esl), hops),
          P, cont))
    case Con{False{}, +a2} Con{False{}, +b2} 1n+(+r2) hr0 hbl0:
      ops.trim.go.bad(a2, b2, 1n+r2, e_atom, e_sym, m, ops, xs,
        fd, s, k0, ns, sg, env0, n0, bs0, u0, env, n, keep_i,
        hr0, hbl0, ee, hse, hxs, hlt_xs, elen, hkeep_lt, h2_lt, ekeep, e2, henv, hops, P, cont)
    case Con{False{}, _} Nil{} 1n+(+r2) hr0 _:
      succ.ne.zero(P, r2, hr0)

# Run-def invariant (AllVars, HeadInv, PendBad, run.term.ref_ok)
# --------------------------------------------------------------

def AllVars(e: List<&2, Bk.Term>) -> Bool:
  match e:
    case Nil{}:
      True{}
    case Con{Bk.Term.Var{_}, rest}:
      AllVars(rest)
    case Con{_, _}:
      False{}

def env.sub.var(e: List<&2, Bk.Term>, i: Nat, h: {AllVars(e) == True{} : Bool}, -P: Type,
  cont: @+j: Nat -> {El.Env.sub(e, i) == Bk.Term.Var{j} : Bk.Term} -> P) -> P:
  match e i h:
    case Nil{} +i0 _:
      cont(i0, {==})
    case Con{Bk.Term.Var{+j}, _} 0n _:
      cont(j, {==})
    case Con{Bk.Term.Var{_}, +rest} 1n+(+p) h0:
      env.sub.var(rest, p, h0, P, cont)
    case Con{Bk.Term.Ref{_}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Ann{_, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Let{_, _, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Min{_, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Lam{_, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.App{_, _, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Tup{_, _, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Prj{_}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Mat{_, _, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Efq{}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Lab{_}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Rfl{}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Rwt{_, _, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Typ{_}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.All{_, _, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Sig{_, _, _}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Enu{_}, _} _ hf:
      K.ff(P, hf)
    case Con{Bk.Term.Eql{_, _, _}, _} _ hf:
      K.ff(P, hf)

def HeadInv(hd: Maybe<&2, Bool>, t: Bk.Term) -> Data:
  match hd:
    case None{}:
      Unit
    case Some{b}:
      {b == El.Term.takes(El.Term.head(t)) : Bool}

def head.takes.eq(hd: Maybe<&2, Bool>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, h: HeadInv(hd, Bk.Term.App{q, f, x})) ->
  {Nv.Head.takes(hd, f) == El.Term.takes(El.Term.head(f)) : Bool}:
  match hd h:
    case None{} _:
      {==}
    case Some{_} e:
      e

def PendBad(ds: List<&2, Nv.Pend>, xs: List<&2, El.Arg>, p: Fa.Sym) -> Data:
  match ds xs:
    case Nil{} Nil{}:
      Unit
    case Con{Nv.Pend.arg{_}, drest} Con{El.Arg{q, Bk.Term.Var{_}}, xrest}:
      match p:
        case Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}, Fa.Sym.list{_, a, prest}}:
          K.P2({j == Cd0.Name.quan(Cd0.Quan.is_dead(q)) : List<&2, Word(8n)>},
            K.P2({a == BadSym() : Fa.Sym}, PendBad(drest, xrest, prest)))
        case _:
          Empty
    case _ _:
      Empty

def pend_bad.args(ds: List<&2, Nv.Pend>, xs: List<&2, El.Arg>, +p: Fa.Sym, h: PendBad(ds, xs, p)) ->
  {Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}:
  match ds xs h:
    case Nil{} Nil{} _:
      {==}
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} _:
      {==}
    case Nil{} Con{_, _} e:
      Empty.absurd({Nil{} == Nil{} : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Nil{} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Ref{_}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Ann{_, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Let{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Min{_, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Lam{_, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.App{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Tup{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Prj{_}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Mat{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Efq{}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Lab{_}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Rfl{}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Rwt{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Typ{_}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.All{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Sig{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Enu{_}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Eql{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.two{_}, _} _ e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.field{_}, _} _ e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)
    case Con{Nv.Pend.fields{_, _}, _} _ e:
      Empty.absurd({Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>}, e)

def pend_bad.args_ops(ds: List<&2, Nv.Pend>, xs: List<&2, El.Arg>, +p: Fa.Sym, +pa: Cd0.Atom, +m: Nat, +ops: List<&2, Nv.Op>, h: PendBad(ds, xs, p)) ->
  {Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}:
  match ds xs h:
    case Nil{} Nil{} _:
      {==}
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} _:
      {==}
    case Nil{} Con{_, _} e:
      Empty.absurd({Nv.Ops{ops, pa, m} == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Nil{} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Ref{_}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Ann{_, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Let{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Min{_, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Lam{_, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.App{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Tup{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Prj{_}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Mat{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Efq{}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Lab{_}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Rfl{}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Rwt{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Typ{_}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.All{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Sig{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Enu{_}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Eql{_, _, _}}, _} e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.two{_}, _} _ e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.field{_}, _} _ e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)
    case Con{Nv.Pend.fields{_, _}, _} _ e:
      Empty.absurd({Nv.Pend.args.ops(ds, pa, m, ops) == Nv.Ops{ops, pa, m} : Nv.Ops}, e)

def run.code.expect.ok(dead: Bool, dead_a: Bool, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +c: Cd0.Code, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  e3: {EnvAt(env, 3n) == Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead_a)}) : Fa.Sym},
  hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  hc: {dead == dead_a : Bool} -> FlatRefOk(Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Code.expect(dead, Cd0.Atom.loc{3n}, c)), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match dead dead_a:
    case True{} True{}:
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.mat{Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), c, Cd0.Code.stuck{}}),
        Cd0.Code.mat{Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), Who.Code.with(fd, c), Who.Code.with(fd, Cd0.Code.stuck{})},
        code.with.mat(fd, Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), c, Cd0.Code.stuck{})) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Sym, EnvAt(env, 3n), Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(True{})}), e3) :
        FlatRefOk(Fa.Flat.mat(Fa.Sym.at(_), Cd0.Name.quan(True{}), bs, u, z => Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), z => Fa.Code.flat(Who.Code.with(fd, Cd0.Code.stuck{}), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), z => Fa.Flat.or(Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), bs2 => u2 => Fa.Code.flat(Who.Code.with(fd, Cd0.Code.stuck{}), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Sym.at(_), Cd0.Name.quan(True{}), ch, cm})), sg, Nt.Home.def{s, k0}, u)
      hc({==})
    case False{} False{}:
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.mat{Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), Cd0.Code.stuck{}, c}),
        Cd0.Code.mat{Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), Who.Code.with(fd, Cd0.Code.stuck{}), Who.Code.with(fd, c)},
        code.with.mat(fd, Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), Cd0.Code.stuck{}, c)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Sym, EnvAt(env, 3n), Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(False{})}), e3) :
        FlatRefOk(Fa.Flat.mat(Fa.Sym.at(_), Cd0.Name.quan(True{}), bs, u, z => Fa.Code.flat(Who.Code.with(fd, Cd0.Code.stuck{}), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), z => Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), z => Fa.Flat.or(Fa.Code.flat(Who.Code.with(fd, Cd0.Code.stuck{}), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), bs2 => u2 => Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Sym.at(_), Cd0.Name.quan(True{}), ch, cm})), sg, Nt.Home.def{s, k0}, u)
      hc({==})
    case True{} False{}:
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.mat{Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), c, Cd0.Code.stuck{}}),
        Cd0.Code.mat{Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), Who.Code.with(fd, c), Who.Code.with(fd, Cd0.Code.stuck{})},
        code.with.mat(fd, Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), c, Cd0.Code.stuck{})) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Sym, EnvAt(env, 3n), Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(False{})}), e3) :
        FlatRefOk(Fa.Flat.mat(Fa.Sym.at(_), Cd0.Name.quan(True{}), bs, u, z => Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), z => Fa.Code.flat(Who.Code.with(fd, Cd0.Code.stuck{}), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), z => Fa.Flat.or(Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), bs2 => u2 => Fa.Code.flat(Who.Code.with(fd, Cd0.Code.stuck{}), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Sym.at(_), Cd0.Name.quan(True{}), ch, cm})), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.stuck{}), Cd0.Code.stuck{}, code.with.stuck(fd)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))
    case False{} True{}:
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.mat{Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), Cd0.Code.stuck{}, c}),
        Cd0.Code.mat{Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), Who.Code.with(fd, Cd0.Code.stuck{}), Who.Code.with(fd, c)},
        code.with.mat(fd, Cd0.Atom.loc{3n}, Cd0.Name.quan(True{}), Cd0.Code.stuck{}, c)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Sym, EnvAt(env, 3n), Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(True{})}), e3) :
        FlatRefOk(Fa.Flat.mat(Fa.Sym.at(_), Cd0.Name.quan(True{}), bs, u, z => Fa.Code.flat(Who.Code.with(fd, Cd0.Code.stuck{}), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), z => Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), z => Fa.Flat.or(Fa.Code.flat(Who.Code.with(fd, Cd0.Code.stuck{}), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), bs2 => u2 => Fa.Code.flat(Who.Code.with(fd, c), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Sym.at(_), Cd0.Name.quan(True{}), ch, cm})), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.stuck{}), Cd0.Code.stuck{}, code.with.stuck(fd)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))

def env.cut3(+a0: Cd0.Atom, +a1: Cd0.Atom, +a2: Cd0.Atom, +env: Fa.Env()) ->
  Fa.Env():
  Fa.Env.cut([a0, a1, a2], env, Lv.Levels.none(Fa.Sym))

def env.cut3.ok(+a0: Cd0.Atom, +a1: Cd0.Atom, +a2: Cd0.Atom, +env: Fa.Env(), +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  h0: {SymRefOk(Fa.Env.sym(env, a0), sg, own_h, u) == True{} : Bool},
  h1: {SymRefOk(Fa.Env.sym(env, a1), sg, own_h, u) == True{} : Bool},
  h2: {SymRefOk(Fa.Env.sym(env, a2), sg, own_h, u) == True{} : Bool}) ->
  EnvRefOk(env.cut3(a0, a1, a2, env), sg, own_h, u):
  ((h2, ((h1, ({==}, {==})), (h0, ({==}, {==})))), {==})

def code.enter.some(ds: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +a: Cd0.Atom, +p: Cd0.Atom, +c: Cd0.Code) ->
  {Nv.Code.enter(ds, Some{k}, a, p, c) == Cd0.Code.cut{[a, p, Nv.Atom.all()], c} : Cd0.Code}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def run.lam.bind.go(sb: List<&2, Bool>, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +drest: List<&2, Nv.Pend>, +cb: Cd0.Code,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +e_sym: Fa.Sym, +p_rest: Fa.Sym, +all_sym: Fa.Sym,
  hbl: BadList(CountTrue(Nv.Mask.tail(sb)), e_sym),
  +e0: {EnvAt(env, 0n) == e_sym : Fa.Sym},
  +e5: {EnvAt(env, 5n) == BadSym() : Fa.Sym},
  +e6: {EnvAt(env, 6n) == p_rest : Fa.Sym},
  +e2: {EnvAt(env, 2n) == all_sym : Fa.Sym},
  +elen: {EnvLen(env) == 7n : Nat},
  +he_ok: {SymRefOk(e_sym, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  +hp_ok: {SymRefOk(p_rest, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  +hall_ok: {SymRefOk(all_sym, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  ih: @+env2: Fa.Env() -> @+n2: Nat -> @+e_sym2: Fa.Sym ->
    {EnvLen(env2) == 3n : Nat} ->
    {EnvAt(env2, 0n) == e_sym2 : Fa.Sym} ->
    {EnvAt(env2, 1n) == p_rest : Fa.Sym} ->
    {EnvAt(env2, 2n) == all_sym : Fa.Sym} ->
    BadList(CountTrue(sb), e_sym2) ->
    EnvRefOk(env2, sg, Nt.Home.def{s, k0}, u) ->
    FlatRefOk(Fa.Code.flat(Who.Code.with(fd, cb), Fa.Place{Nt.Home.def{s, k0}, ns}, env2, n2, bs, u), sg, Nt.Home.def{s, k0}, u)) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Ops.enter(Some{k}, Nv.Ops.bind(Nv.Mask.head(sb), Cd0.Atom.loc{5n}, Nv.Atom.e(), 7n, Nil{}), drest, Cd0.Atom.loc{6n}, cb)),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match sb hbl:
    case Nil{} _:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      %Equal.sym(Cd0.Code, Nv.Code.enter(drest, Some{k}, Nv.Atom.e(), Cd0.Atom.loc{6n}, cb),
        Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all()], cb},
        code.enter.some(drest, k, Nv.Atom.e(), Cd0.Atom.loc{6n}, cb)) :
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, _), Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all()], cb}),
        Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all()], Who.Code.with(fd, cb)},
        code.with.cut(fd, [Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all()], cb)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      ih(env.cut3(Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all(), env), n, e_sym, {==}, e0, e6, e2, Unit{},
        env.cut3.ok(Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all(), env, sg, own_h, u,
          (%Equal.sym(Fa.Sym, EnvAt(env, 0n), e_sym, e0) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; he_ok),
          (%Equal.sym(Fa.Sym, EnvAt(env, 6n), p_rest, e6) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; hp_ok),
          (%Equal.sym(Fa.Sym, EnvAt(env, 2n), all_sym, e2) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; hall_ok)))
    case Con{False{}, _} hbl0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      %Equal.sym(Cd0.Code, Nv.Code.enter(drest, Some{k}, Nv.Atom.e(), Cd0.Atom.loc{6n}, cb),
        Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all()], cb},
        code.enter.some(drest, k, Nv.Atom.e(), Cd0.Atom.loc{6n}, cb)) :
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, _), Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all()], cb}),
        Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all()], Who.Code.with(fd, cb)},
        code.with.cut(fd, [Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all()], cb)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      ih(env.cut3(Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all(), env), n, e_sym, {==}, e0, e6, e2, hbl0,
        env.cut3.ok(Nv.Atom.e(), Cd0.Atom.loc{6n}, Nv.Atom.all(), env, sg, own_h, u,
          (%Equal.sym(Fa.Sym, EnvAt(env, 0n), e_sym, e0) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; he_ok),
          (%Equal.sym(Fa.Sym, EnvAt(env, 6n), p_rest, e6) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; hp_ok),
          (%Equal.sym(Fa.Sym, EnvAt(env, 2n), all_sym, e2) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; hall_ok)))
    case Con{True{}, +sb2} hbl0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +c_cut : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, Nv.Atom.all()], cb}
      +ew : {Who.Code.with(fd, Cd0.Code.con{Cd0.Atom.loc{5n}, Nv.Atom.e(), c_cut}) ==
             Cd0.Code.con{Cd0.Atom.loc{5n}, Nv.Atom.e(), Cd0.Code.cut{[Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, Nv.Atom.all()], Who.Code.with(fd, cb)}} : Cd0.Code} =
        Equal.trans(Cd0.Code,
          Who.Code.with(fd, Cd0.Code.con{Cd0.Atom.loc{5n}, Nv.Atom.e(), c_cut}),
          Cd0.Code.con{Cd0.Atom.loc{5n}, Nv.Atom.e(), Who.Code.with(fd, c_cut)},
          Cd0.Code.con{Cd0.Atom.loc{5n}, Nv.Atom.e(), Cd0.Code.cut{[Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, Nv.Atom.all()], Who.Code.with(fd, cb)}},
          code.with.con(fd, Cd0.Atom.loc{5n}, Nv.Atom.e(), c_cut),
          Equal.cong(Cd0.Code, Cd0.Code, z => Cd0.Code.con{Cd0.Atom.loc{5n}, Nv.Atom.e(), z},
            Who.Code.with(fd, c_cut), Cd0.Code.cut{[Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, Nv.Atom.all()], Who.Code.with(fd, cb)},
            code.with.cut(fd, [Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, Nv.Atom.all()], cb)))
      +h5_ok : {SymRefOk(EnvAt(env, 5n), sg, own_h, u) == True{} : Bool} =
        (%Equal.sym(Fa.Sym, EnvAt(env, 5n), BadSym(), e5) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; {==})
      +h0_ok : {SymRefOk(EnvAt(env, 0n), sg, own_h, u) == True{} : Bool} =
        (%Equal.sym(Fa.Sym, EnvAt(env, 0n), e_sym, e0) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; he_ok)
      +new_e : Fa.Sym = Fa.Sym.list{n, EnvAt(env, 5n), EnvAt(env, 0n)}
      +hnew_ok = K.and.i(SymRefOk(EnvAt(env, 5n), sg, own_h, u), SymRefOk(EnvAt(env, 0n), sg, own_h, u), h5_ok, h0_ok)
      +env1 = Fa.Env.push(env, new_e)
      +e7 : {EnvAt(env1, 7n) == new_e : Fa.Sym} = (%elen : {EnvAt(env1, _) == new_e : Fa.Sym}; env.at.push(env, new_e))
      +hlt6 : {Nat.is_lt(6n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), 7n, elen) : {Nat.is_lt(6n, _) == True{} : Bool}; {==})
      +hlt2 : {Nat.is_lt(2n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), 7n, elen) : {Nat.is_lt(2n, _) == True{} : Bool}; {==})
      +e6_1 : {EnvAt(env1, 6n) == p_rest : Fa.Sym} = Equal.trans(Fa.Sym, EnvAt(env1, 6n), EnvAt(env, 6n), p_rest, env.at.old(env, new_e, 6n, hlt6), e6)
      +e2_1 : {EnvAt(env1, 2n) == all_sym : Fa.Sym} = Equal.trans(Fa.Sym, EnvAt(env1, 2n), EnvAt(env, 2n), all_sym, env.at.old(env, new_e, 2n, hlt2), e2)
      +hbl_new : BadList(1n+CountTrue(sb2), new_e) =
        (e5, (%Equal.sym(Fa.Sym, EnvAt(env, 0n), e_sym, e0) : BadList(CountTrue(sb2), _); hbl0))
      +ha5 = sym.at.ref_ok(EnvAt(env, 5n), sg, own_h, u, h5_ok)
      +ha0 = sym.at.ref_ok(EnvAt(env, 0n), sg, own_h, u, h0_ok)
      %Equal.sym(Cd0.Code, Nv.Code.enter(drest, Some{k}, Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, cb), c_cut,
        code.enter.some(drest, k, Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, cb)) :
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Cd0.Code.con{Cd0.Atom.loc{5n}, Nv.Atom.e(), _}), Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.con{Cd0.Atom.loc{5n}, Nv.Atom.e(), c_cut}),
        Cd0.Code.con{Cd0.Atom.loc{5n}, Nv.Atom.e(), Cd0.Code.cut{[Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, Nv.Atom.all()], Who.Code.with(fd, cb)}}, ew) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      flat.with.ref_ok(Fa.Code.flat(Who.Code.with(fd, cb), Fa.Place{own_h, ns}, env.cut3(Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, Nv.Atom.all(), env1), 1n+n, bs, u),
        d => Fl.Code.op{Fl.Op.con{Fa.Sym.at(EnvAt(env, 5n)), Fa.Sym.at(EnvAt(env, 0n))}, d}, sg, own_h, u,
        ih(env.cut3(Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, Nv.Atom.all(), env1), 1n+n, new_e, {==}, e7, e6_1, e2_1, hbl_new,
          env.cut3.ok(Cd0.Atom.loc{7n}, Cd0.Atom.loc{6n}, Nv.Atom.all(), env1, sg, own_h, u,
            (%Equal.sym(Fa.Sym, EnvAt(env1, 7n), new_e, e7) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; hnew_ok),
            (%Equal.sym(Fa.Sym, EnvAt(env1, 6n), p_rest, e6_1) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; hp_ok),
            (%Equal.sym(Fa.Sym, EnvAt(env1, 2n), all_sym, e2_1) : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; hall_ok))),
        +d => +u2 => +hle => hd =>
          K.and.i(FlAtomRefOk(Fa.Sym.at(EnvAt(env, 5n)), sg, own_h, u2) && FlAtomRefOk(Fa.Sym.at(EnvAt(env, 0n)), sg, own_h, u2), FlCodeRefOk(d, sg, own_h, u2),
            K.and.i(FlAtomRefOk(Fa.Sym.at(EnvAt(env, 5n)), sg, own_h, u2), FlAtomRefOk(Fa.Sym.at(EnvAt(env, 0n)), sg, own_h, u2),
              fl.atom.ref_ok.mono(Fa.Sym.at(EnvAt(env, 5n)), sg, own_h, u, u2, hle, ha5),
              fl.atom.ref_ok.mono(Fa.Sym.at(EnvAt(env, 0n)), sg, own_h, u, u2, hle, ha0)), hd))

def run.lam.data.go(p_q: Bk.Quan, qa: Bk.Quan, +sb: List<&2, Bool>, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +drest: List<&2, Nv.Pend>, +cb: Cd0.Code,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +e_sym: Fa.Sym, +p_rest: Fa.Sym, +all_sym: Fa.Sym,
  edead: {Cd0.Quan.is_dead(p_q) == Cd0.Quan.is_dead(qa) : Bool},
  hbl: BadList(CountTrue(Nv.Mask.tail(sb)), e_sym),
  +e0: {EnvAt(env, 0n) == e_sym : Fa.Sym},
  +e5: {EnvAt(env, 5n) == BadSym() : Fa.Sym},
  +e6: {EnvAt(env, 6n) == p_rest : Fa.Sym},
  +e2: {EnvAt(env, 2n) == all_sym : Fa.Sym},
  +elen: {EnvLen(env) == 7n : Nat},
  +he_ok: {SymRefOk(e_sym, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  +hp_ok: {SymRefOk(p_rest, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  +hall_ok: {SymRefOk(all_sym, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  ih: @+v_idx: Nat -> {El.Quan.binds(p_q, qa, Bk.Term.Var{v_idx}) == True{} : Bool} ->
    @+env2: Fa.Env() -> @+n2: Nat -> @+e_sym2: Fa.Sym ->
    {EnvLen(env2) == 3n : Nat} ->
    {EnvAt(env2, 0n) == e_sym2 : Fa.Sym} ->
    {EnvAt(env2, 1n) == p_rest : Fa.Sym} ->
    {EnvAt(env2, 2n) == all_sym : Fa.Sym} ->
    BadList(CountTrue(sb), e_sym2) ->
    EnvRefOk(env2, sg, Nt.Home.def{s, k0}, u) ->
    FlatRefOk(Fa.Code.flat(Who.Code.with(fd, cb), Fa.Place{Nt.Home.def{s, k0}, ns}, env2, n2, bs, u), sg, Nt.Home.def{s, k0}, u)) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Lam.bind(Some{k}, p_q, sb, Cd0.Atom.loc{5n}, 7n, drest, Cd0.Atom.loc{6n}, cb)),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match p_q qa edead:
    case Bk.Quan.Q2{} _ _:
      +c_in = Nv.Ops.enter(Some{k}, Nv.Ops.bind(Nv.Mask.head(sb), Cd0.Atom.loc{5n}, Nv.Atom.e(), 7n, Nil{}), drest, Cd0.Atom.loc{6n}, cb)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.data{Cd0.Atom.loc{5n}, c_in}), Cd0.Code.data{Cd0.Atom.loc{5n}, Who.Code.with(fd, c_in)},
        code.with.data(fd, Cd0.Atom.loc{5n}, c_in)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Fa.Sym, EnvAt(env, 5n), BadSym(), e5) :
        FlatRefOk(Fa.Flat.test(Fa.Sym.at(_), v => Fl.Val.is_data(v), bs, u, z => Fa.Code.flat(Who.Code.with(fd, c_in), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), d => Fl.Code.data{Fa.Sym.at(_), d}), sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))
    case Bk.Quan.Q0{} Bk.Quan.Q0{} _:
      run.lam.bind.go(sb, fd, s, k0, ns, sg, k, drest, cb, env, n, bs, u, e_sym, p_rest, all_sym, hbl, e0, e5, e6, e2, elen, he_ok, hp_ok, hall_ok,
        +env2 => +n2 => +es2 => el2 => e02 => e12 => e22 => hbl2 => henv2 => ih(0n, {==}, env2, n2, es2, el2, e02, e12, e22, hbl2, henv2))
    case Bk.Quan.Q1{} Bk.Quan.Q1{} _:
      run.lam.bind.go(sb, fd, s, k0, ns, sg, k, drest, cb, env, n, bs, u, e_sym, p_rest, all_sym, hbl, e0, e5, e6, e2, elen, he_ok, hp_ok, hall_ok,
        +env2 => +n2 => +es2 => el2 => e02 => e12 => e22 => hbl2 => henv2 => ih(0n, {==}, env2, n2, es2, el2, e02, e12, e22, hbl2, henv2))
    case Bk.Quan.Q1{} Bk.Quan.Q2{} _:
      run.lam.bind.go(sb, fd, s, k0, ns, sg, k, drest, cb, env, n, bs, u, e_sym, p_rest, all_sym, hbl, e0, e5, e6, e2, elen, he_ok, hp_ok, hall_ok,
        +env2 => +n2 => +es2 => el2 => e02 => e12 => e22 => hbl2 => henv2 => ih(0n, {==}, env2, n2, es2, el2, e02, e12, e22, hbl2, henv2))
    case Bk.Quan.Q0{} Bk.Quan.Q1{} ef:
      K.ft(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Lam.bind(Some{k}, Bk.Quan.Q0{}, sb, Cd0.Atom.loc{5n}, 7n, drest, Cd0.Atom.loc{6n}, cb)),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), ef)
    case Bk.Quan.Q0{} Bk.Quan.Q2{} ef:
      K.ft(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Lam.bind(Some{k}, Bk.Quan.Q0{}, sb, Cd0.Atom.loc{5n}, 7n, drest, Cd0.Atom.loc{6n}, cb)),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), ef)
    case Bk.Quan.Q1{} Bk.Quan.Q0{} ef:
      K.ff(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Lam.bind(Some{k}, Bk.Quan.Q1{}, sb, Cd0.Atom.loc{5n}, 7n, drest, Cd0.Atom.loc{6n}, cb)),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), ef)

def quan.binds.var(p_q: Bk.Quan, +qa: Bk.Quan, +v_idx: Nat) ->
  {El.Quan.binds(p_q, qa, Bk.Term.Var{0n}) == El.Quan.binds(p_q, qa, Bk.Term.Var{v_idx}) : Bool}:
  match p_q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def run.lam.step(ds: List<&2, Nv.Pend>, xs: List<&2, El.Arg>, p_sym: Fa.Sym, ob: Nv.Out,
  +p_q: Bk.Quan, +b: Bk.Term, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +e_trm: List<&2, Bk.Term>, +tn: List<&2, Bool>,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +e_sym: Fa.Sym, +all_sym: Fa.Sym,
  hpb: PendBad(ds, xs, p_sym),
  +eob: {Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), Nv.Pend.some(ds)), tn}, Some{k}, None{}, Nv.Lam.rest(Nv.Pend.some(ds))) == ob : Nv.Out},
  hbl: BadList(CountTrue(Out.s(Nv.Lam.out(Some{k}, ds, p_q, ob))), e_sym),
  hwaits: {El.Eval.waits(El.Eval.walk(Bk.Term.Lam{p_q, b}, e_trm, xs)) == False{} : Bool},
  +elen: {EnvLen(env) == 3n : Nat},
  +e0: {EnvAt(env, 0n) == e_sym : Fa.Sym},
  +e1: {EnvAt(env, 1n) == p_sym : Fa.Sym},
  +e2: {EnvAt(env, 2n) == all_sym : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u),
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  ih: @+qa: Bk.Quan -> @+v_idx: Nat -> @+drest: List<&2, Nv.Pend> -> @+xrest: List<&2, El.Arg> -> @+prest: Fa.Sym ->
    @+env2: Fa.Env() -> @+n2: Nat -> @+e_sym2: Fa.Sym -> @+t0: Bool ->
    {ds == Con{Nv.Pend.arg{t0}, drest} : List<&2, Nv.Pend>} ->
    {El.Eval.waits(El.Eval.walk(b, Con{Bk.Term.Var{v_idx}, e_trm}, xrest)) == False{} : Bool} ->
    {EnvLen(env2) == 3n : Nat} ->
    {EnvAt(env2, 0n) == e_sym2 : Fa.Sym} ->
    {EnvAt(env2, 1n) == prest : Fa.Sym} ->
    {EnvAt(env2, 2n) == all_sym : Fa.Sym} ->
    BadList(CountTrue(Out.s(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), Con{Nv.Pend.arg{t0}, drest}), tn}, Some{k}, None{}, drest))), e_sym2) ->
    PendBad(drest, xrest, prest) ->
    EnvRefOk(env2, sg, Nt.Home.def{s, k0}, u) ->
    FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), Con{Nv.Pend.arg{t0}, drest}), tn}, Some{k}, None{}, drest))),
      Fa.Place{Nt.Home.def{s, k0}, ns}, env2, n2, bs, u), sg, Nt.Home.def{s, k0}, u)) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match ds xs p_sym ob hpb eob hbl hwaits:
    case Nil{} Nil{} _ _ _ _ _ hw:
      K.ft(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, Nil{}, p_q, ob))),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), hw)
    case Con{Nv.Pend.arg{+t0}, +drest} Con{El.Arg{+qa, Bk.Term.Var{+v_idx}}, +xrest}
         Fa.Sym.list{+i1, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{+j}}}, Fa.Sym.list{+i2, +a_s, +prest}}
         Nv.Out{+sb, +cb, +rb, +ab, +pb}
         Tuple{ej, Tuple{ea, hpb_rest}} +eob0 hbl0 hw0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +he_ok : {SymRefOk(e_sym, sg, own_h, u) == True{} : Bool} =
        (%e0 : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, 0n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv))
      +hp_ok0 : {SymRefOk(Fa.Sym.list{i1, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}, Fa.Sym.list{i2, a_s, prest}}, sg, own_h, u) == True{} : Bool} =
        (%e1 : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, 1n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv))
      +hp_rest_ok : {SymRefOk(prest, sg, own_h, u) == True{} : Bool} =
        K.and.r(SymRefOk(a_s, sg, own_h, u), SymRefOk(prest, sg, own_h, u), hp_ok0)
      +hall_ok : {SymRefOk(all_sym, sg, own_h, u) == True{} : Bool} =
        (%e2 : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, 2n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv))
      +s_j : Fa.Sym = Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}
      +s_tail : Fa.Sym = Fa.Sym.list{i2, a_s, prest}
      +env1 = Fa.Env.push(Fa.Env.push(env, s_j), s_tail)
      +env2 = Fa.Env.push(Fa.Env.push(env1, a_s), prest)
      +elen1 = env.len.push2(env, s_j, s_tail, 3n, elen)
      +elen2 = env.len.push2(env1, a_s, prest, 5n, elen1)
      +e3_1 : {EnvAt(env1, 3n) == Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(Cd0.Quan.is_dead(qa))}) : Fa.Sym} =
        Equal.trans(Fa.Sym, EnvAt(env1, 3n), s_j, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(Cd0.Quan.is_dead(qa))}),
          (%elen : {EnvAt(env1, _) == s_j : Fa.Sym}; env.at.push2.fst(env, s_j, s_tail)),
          Equal.cong(List<&2, Word(8n)>, Fa.Sym, z => Fa.Sym.imm(Fl.Val.lab{z}), j, Cd0.Name.quan(Cd0.Quan.is_dead(qa)), ej))
      +e4_1 : {EnvAt(env1, 4n) == s_tail : Fa.Sym} = (%elen : {EnvAt(env1, 1n+_) == s_tail : Fa.Sym}; env.at.push2.snd(env, s_j, s_tail))
      +hlt0_3 : {Nat.is_lt(0n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), 3n, elen) : {Nat.is_lt(0n, _) == True{} : Bool}; {==})
      +hlt2_3 : {Nat.is_lt(2n, EnvLen(env)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env), 3n, elen) : {Nat.is_lt(2n, _) == True{} : Bool}; {==})
      +hlt0_5 : {Nat.is_lt(0n, EnvLen(env1)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env1), 5n, elen1) : {Nat.is_lt(0n, _) == True{} : Bool}; {==})
      +hlt2_5 : {Nat.is_lt(2n, EnvLen(env1)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env1), 5n, elen1) : {Nat.is_lt(2n, _) == True{} : Bool}; {==})
      +e0_2 : {EnvAt(env2, 0n) == e_sym : Fa.Sym} =
        Equal.trans(Fa.Sym, EnvAt(env2, 0n), EnvAt(env1, 0n), e_sym, env.at.push2.old(env1, a_s, prest, 0n, hlt0_5),
          Equal.trans(Fa.Sym, EnvAt(env1, 0n), EnvAt(env, 0n), e_sym, env.at.push2.old(env, s_j, s_tail, 0n, hlt0_3), e0))
      +e2_2 : {EnvAt(env2, 2n) == all_sym : Fa.Sym} =
        Equal.trans(Fa.Sym, EnvAt(env2, 2n), EnvAt(env1, 2n), all_sym, env.at.push2.old(env1, a_s, prest, 2n, hlt2_5),
          Equal.trans(Fa.Sym, EnvAt(env1, 2n), EnvAt(env, 2n), all_sym, env.at.push2.old(env, s_j, s_tail, 2n, hlt2_3), e2))
      +e5_2 : {EnvAt(env2, 5n) == BadSym() : Fa.Sym} =
        Equal.trans(Fa.Sym, EnvAt(env2, 5n), a_s, BadSym(), (%elen1 : {EnvAt(env2, _) == a_s : Fa.Sym}; env.at.push2.fst(env1, a_s, prest)), ea)
      +e6_2 : {EnvAt(env2, 6n) == prest : Fa.Sym} =
        (%elen1 : {EnvAt(env2, 1n+_) == prest : Fa.Sym}; env.at.push2.snd(env1, a_s, prest))
      +c_in = Nv.Code.expect(Cd0.Quan.is_dead(p_q), Cd0.Atom.loc{3n}, Cd0.Code.open{Cd0.Atom.loc{4n}, Nv.Lam.bind(Some{k}, p_q, sb, Cd0.Atom.loc{5n}, 7n, drest, Cd0.Atom.loc{6n}, cb)})
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), c_in}), Cd0.Code.open{Nv.Atom.p(), Who.Code.with(fd, c_in)}, code.with.open(fd, Nv.Atom.p(), c_in)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      %Equal.sym(Fa.Sym, EnvAt(env, 1n), Fa.Sym.list{i1, s_j, s_tail}, e1) :
        FlatRefOk(Fa.Flat.open(_, n, s1 => s2 => n2 => Fa.Code.flat(Who.Code.with(fd, c_in), Fa.Place{own_h, ns}, Fa.Env.push(Fa.Env.push(env, s1), s2), n2, bs, u)), sg, own_h, u)
      run.code.expect.ok(Cd0.Quan.is_dead(p_q), Cd0.Quan.is_dead(qa), fd, s, k0, ns, sg,
        Cd0.Code.open{Cd0.Atom.loc{4n}, Nv.Lam.bind(Some{k}, p_q, sb, Cd0.Atom.loc{5n}, 7n, drest, Cd0.Atom.loc{6n}, cb)},
        env1, n, bs, u, e3_1, hbs,
        edead =>
          +c_bind = Nv.Lam.bind(Some{k}, p_q, sb, Cd0.Atom.loc{5n}, 7n, drest, Cd0.Atom.loc{6n}, cb)
          %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Cd0.Atom.loc{4n}, c_bind}), Cd0.Code.open{Cd0.Atom.loc{4n}, Who.Code.with(fd, c_bind)}, code.with.open(fd, Cd0.Atom.loc{4n}, c_bind)) :
            FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env1, n, bs, u), sg, own_h, u)
          %Equal.sym(Fa.Sym, EnvAt(env1, 4n), s_tail, e4_1) :
            FlatRefOk(Fa.Flat.open(_, n, s1 => s2 => n2 => Fa.Code.flat(Who.Code.with(fd, c_bind), Fa.Place{own_h, ns}, Fa.Env.push(Fa.Env.push(env1, s1), s2), n2, bs, u)), sg, own_h, u)
          run.lam.data.go(p_q, qa, sb, fd, s, k0, ns, sg, k, drest, cb, env2, n, bs, u, e_sym, prest, all_sym, edead, hbl0,
            e0_2, e5_2, e6_2, e2_2, elen2, he_ok, hp_rest_ok, hall_ok, hbs,
            +v0 => hbinds => +env3 => +n3 => +es3 => el3 => e03 => e13 => e23 => hbl3 => henv3 =>
              +hbinds_v : {El.Quan.binds(p_q, qa, Bk.Term.Var{v_idx}) == True{} : Bool} =
                Equal.trans(Bool, El.Quan.binds(p_q, qa, Bk.Term.Var{v_idx}), El.Quan.binds(p_q, qa, Bk.Term.Var{0n}), True{},
                  Equal.sym(Bool, El.Quan.binds(p_q, qa, Bk.Term.Var{0n}), El.Quan.binds(p_q, qa, Bk.Term.Var{v_idx}), quan.binds.var(p_q, qa, v_idx)),
                  Equal.trans(Bool, El.Quan.binds(p_q, qa, Bk.Term.Var{0n}), El.Quan.binds(p_q, qa, Bk.Term.Var{v0}), True{},
                    quan.binds.var(p_q, qa, v0), hbinds))
              +hw_b : {El.Eval.waits(El.Eval.walk(b, Con{Bk.Term.Var{v_idx}, e_trm}, xrest)) == False{} : Bool} =
                (%hbinds_v :
                  {El.Eval.waits(El.Eval.walk.if(_, El.Eval.walk(b, Con{Bk.Term.Var{v_idx}, e_trm}, xrest))) == False{} : Bool}; hw0)
              +ec_ob : {Nv.Out.code(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), Con{Nv.Pend.arg{t0}, drest}), tn}, Some{k}, None{}, drest)) == cb : Cd0.Code} =
                Equal.cong(Nv.Out, Cd0.Code, z => Nv.Out.code(z), Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), Con{Nv.Pend.arg{t0}, drest}), tn}, Some{k}, None{}, drest), Nv.Out{sb, cb, rb, ab, pb}, eob0)
              +es_ob : {Out.s(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), Con{Nv.Pend.arg{t0}, drest}), tn}, Some{k}, None{}, drest)) == sb : List<&2, Bool>} =
                Equal.cong(Nv.Out, List<&2, Bool>, z => Out.s(z), Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), Con{Nv.Pend.arg{t0}, drest}), tn}, Some{k}, None{}, drest), Nv.Out{sb, cb, rb, ab, pb}, eob0)
              %ec_ob : FlatRefOk(Fa.Code.flat(Who.Code.with(fd, _), Fa.Place{own_h, ns}, env3, n3, bs, u), sg, own_h, u)
              ih(qa, v_idx, drest, xrest, prest, env3, n3, es3, t0, {==}, hw_b, el3, e03, e13, e23,
                (%Equal.sym(List<&2, Bool>, Out.s(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), Con{Nv.Pend.arg{t0}, drest}), tn}, Some{k}, None{}, drest)), sb, es_ob) : BadList(CountTrue(_), es3); hbl3),
                hpb_rest, henv3)))
    case Nil{} Con{_, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, Nil{}, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{_, _} Nil{} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.two{_}, _} Con{_, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.field{_}, _} Con{_, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.fields{_, _}, _} Con{_, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.atom{_} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.list{_, _, _}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.loc{_}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{_}}}, Fa.Sym.atom{_}} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{_, _, _}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{_, _}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{_}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{_}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{_}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{_, _}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{_, _}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{_, _}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{_, _}}}, _} _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Ref{_}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Ann{_, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Let{_, _, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Min{_, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Lam{_, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.App{_, _, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Tup{_, _, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Prj{_}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Mat{_, _, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Efq{}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Lab{_}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Rfl{}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Rwt{_, _, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Typ{_}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.All{_, _, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Sig{_, _, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Enu{_}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Eql{_, _, _}}, _} _ _ e _ _ _:
      Empty.absurd(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Lam.out(Some{k}, ds, p_q, ob))), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), e)

type PendSplit is Data:
  PendSplit.nil{}
  PendSplit.con{t0: Bool, drest: List<&2, Nv.Pend>, qa: Bk.Quan, v_idx: Nat, xrest: List<&2, El.Arg>,
    i1: Nat, j: List<&2, Word(8n)>, i2: Nat, a_s: Fa.Sym, prest: Fa.Sym}

def PendSplitOk(sp: PendSplit, +ds: List<&2, Nv.Pend>, +xs: List<&2, El.Arg>, +p: Fa.Sym) -> Data:
  match sp:
    case PendSplit.nil{}:
      K.P2({ds == Nil{} : List<&2, Nv.Pend>}, {xs == Nil{} : List<&2, El.Arg>})
    case PendSplit.con{t0, drest, qa, v_idx, xrest, i1, j, i2, a_s, prest}:
      K.P2({ds == Con{Nv.Pend.arg{t0}, drest} : List<&2, Nv.Pend>},
        K.P2({xs == Con{El.Arg{qa, Bk.Term.Var{v_idx}}, xrest} : List<&2, El.Arg>},
          K.P2({p == Fa.Sym.list{i1, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}, Fa.Sym.list{i2, a_s, prest}} : Fa.Sym},
            K.P2({j == Cd0.Name.quan(Cd0.Quan.is_dead(qa)) : List<&2, Word(8n)>},
              K.P2({a_s == BadSym() : Fa.Sym}, PendBad(drest, xrest, prest))))))

def pend_bad.split(ds: List<&2, Nv.Pend>, xs: List<&2, El.Arg>, p: Fa.Sym, h: PendBad(ds, xs, p), -P: Type,
  cont: @+sp: PendSplit -> PendSplitOk(sp, ds, xs, p) -> P) -> P:
  match ds xs p h:
    case Nil{} Nil{} _ _:
      cont(PendSplit.nil{}, ({==}, {==}))
    case Con{Nv.Pend.arg{+t0}, +drest} Con{El.Arg{+qa, Bk.Term.Var{+v_idx}}, +xrest}
         Fa.Sym.list{+i1, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{+j}}}, Fa.Sym.list{+i2, +a_s, +prest}}
         Tuple{ej, Tuple{ea, hr}}:
      cont(PendSplit.con{t0, drest, qa, v_idx, xrest, i1, j, i2, a_s, prest}, ({==}, ({==}, ({==}, (ej, (ea, hr))))))
    case Nil{} Con{_, _} _ e:
      Empty.absurd(P, e)
    case Con{_, _} Nil{} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.two{_}, _} Con{_, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.field{_}, _} Con{_, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.fields{_, _}, _} Con{_, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.atom{_} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.list{_, _, _}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.loc{_}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{_}}}, Fa.Sym.atom{_}} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{_, _, _}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{_, _}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{_}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{_}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{_}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{_, _}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{_, _}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{_, _}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Var{_}}, _} Fa.Sym.list{_, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{_, _}}}, _} e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Ref{_}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Ann{_, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Let{_, _, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Min{_, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Lam{_, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.App{_, _, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Tup{_, _, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Prj{_}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Mat{_, _, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Efq{}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Lab{_}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Rfl{}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Rwt{_, _, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Typ{_}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.All{_, _, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Sig{_, _, _}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Enu{_}}, _} _ e:
      Empty.absurd(P, e)
    case Con{Nv.Pend.arg{_}, _} Con{El.Arg{_, Bk.Term.Eql{_, _, _}}, _} _ e:
      Empty.absurd(P, e)

def run.prj.out.go(oh: Nv.Out, +h: Bk.Term, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +t0: Bool, +drest: List<&2, Nv.Pend>,
  +qa: Bk.Quan, +i1: Nat, +j: List<&2, Word(8n)>, +i2: Nat, +a_s: Fa.Sym, +prest: Fa.Sym,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  eoh: {Nv.Term.out(sg, h, tn, Some{k}, None{}, Con{Nv.Pend.two{t0}, drest}) == oh : Nv.Out},
  ej: {j == Cd0.Name.quan(Cd0.Quan.is_dead(qa)) : List<&2, Word(8n)>},
  ea: {a_s == BadSym() : Fa.Sym},
  +elen: {EnvLen(env) == 3n : Nat},
  +e1: {EnvAt(env, 1n) == Fa.Sym.list{i1, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}, Fa.Sym.list{i2, a_s, prest}} : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u),
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Prj.out(Some{k}, Con{Nv.Pend.arg{t0}, drest}, oh))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match oh eoh:
    case Nv.Out{+sh, +ch, +rh, +ah, +ph} eoh0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +s_j : Fa.Sym = Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}
      +s_tail : Fa.Sym = Fa.Sym.list{i2, a_s, prest}
      +env1 = Fa.Env.push(Fa.Env.push(env, s_j), s_tail)
      +e3_1 : {EnvAt(env1, 3n) == Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(Cd0.Quan.is_dead(qa))}) : Fa.Sym} =
        Equal.trans(Fa.Sym, EnvAt(env1, 3n), s_j, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(Cd0.Quan.is_dead(qa))}),
          (%elen : {EnvAt(env1, _) == s_j : Fa.Sym}; env.at.push2.fst(env, s_j, s_tail)),
          Equal.cong(List<&2, Word(8n)>, Fa.Sym, z => Fa.Sym.imm(Fl.Val.lab{z}), j, Cd0.Name.quan(Cd0.Quan.is_dead(qa)), ej))
      +e4_1 : {EnvAt(env1, 4n) == Fa.Sym.list{i2, BadSym(), prest} : Fa.Sym} =
        Equal.trans(Fa.Sym, EnvAt(env1, 4n), s_tail, Fa.Sym.list{i2, BadSym(), prest},
          (%elen : {EnvAt(env1, 1n+_) == s_tail : Fa.Sym}; env.at.push2.snd(env, s_j, s_tail)),
          Equal.cong(Fa.Sym, Fa.Sym, z => Fa.Sym.list{i2, z, prest}, a_s, BadSym(), ea))
      +c_in = Nv.Code.expect(False{}, Cd0.Atom.loc{3n}, Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{4n}, Nv.Atom.all()], ch})
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), c_in}), Cd0.Code.open{Nv.Atom.p(), Who.Code.with(fd, c_in)}, code.with.open(fd, Nv.Atom.p(), c_in)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      %Equal.sym(Fa.Sym, EnvAt(env, 1n), Fa.Sym.list{i1, s_j, s_tail}, e1) :
        FlatRefOk(Fa.Flat.open(_, n, s1 => s2 => n2 => Fa.Code.flat(Who.Code.with(fd, c_in), Fa.Place{own_h, ns}, Fa.Env.push(Fa.Env.push(env, s1), s2), n2, bs, u)), sg, own_h, u)
      run.code.expect.ok(False{}, Cd0.Quan.is_dead(qa), fd, s, k0, ns, sg,
        Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{4n}, Nv.Atom.all()], ch}, env1, n, bs, u, e3_1, hbs,
        _ =>
          +hp_ok0 : {SymRefOk(Fa.Sym.list{i1, s_j, s_tail}, sg, own_h, u) == True{} : Bool} =
            (%e1 : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, 1n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv))
          +henv1 = La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, Fa.Env.push(env, s_j), s_tail, hp_ok0,
            La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, s_j, {==}, henv))
          +env2 = env.cut3(Nv.Atom.e(), Cd0.Atom.loc{4n}, Nv.Atom.all(), env1)
          +henv2 = env.cut3.ok(Nv.Atom.e(), Cd0.Atom.loc{4n}, Nv.Atom.all(), env1, sg, own_h, u,
            La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env1, 0n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv1),
            La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env1, 4n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv1),
            La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env1, 2n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv1))
          +ec : {Nv.Out.code(Nv.Term.out(sg, h, tn, Some{k}, None{}, Con{Nv.Pend.two{t0}, drest})) == ch : Cd0.Code} =
            Equal.cong(Nv.Out, Cd0.Code, z => Nv.Out.code(z), Nv.Term.out(sg, h, tn, Some{k}, None{}, Con{Nv.Pend.two{t0}, drest}), Nv.Out{sh, ch, rh, ah, ph}, eoh0)
          %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{4n}, Nv.Atom.all()], ch}),
            Cd0.Code.cut{[Nv.Atom.e(), Cd0.Atom.loc{4n}, Nv.Atom.all()], Who.Code.with(fd, ch)},
            code.with.cut(fd, [Nv.Atom.e(), Cd0.Atom.loc{4n}, Nv.Atom.all()], ch)) :
            FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env1, n, bs, u), sg, own_h, u)
          %ec : FlatRefOk(Fa.Code.flat(Who.Code.with(fd, _), Fa.Place{own_h, ns}, env2, n, bs, u), sg, own_h, u)
          term.two_bad.ref_ok(h, fd, s, k0, ns, sg, tn, k, None{}, t0, drest, env2, n, bs, u, i2, prest, {==}, e4_1, henv2, hbs))

def run.prj.step(sp: PendSplit, +h: Bk.Term, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +e_trm: List<&2, Bk.Term>, +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +ds: List<&2, Nv.Pend>, +xs: List<&2, El.Arg>, +p_sym: Fa.Sym,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  hsp: PendSplitOk(sp, ds, xs, p_sym),
  hwaits: {El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e_trm, xs)) == False{} : Bool},
  +elen: {EnvLen(env) == 3n : Nat}, +e1: {EnvAt(env, 1n) == p_sym : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u), +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Prj.out(Some{k}, ds, Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Prj.rest(Nv.Pend.some(ds)))))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match sp hsp:
    case PendSplit.nil{} Tuple{_, ex_nil}:
      +hw : {El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e_trm, Nil{})) == False{} : Bool} =
        (%ex_nil : {El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e_trm, _)) == False{} : Bool}; hwaits)
      K.ft(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Prj.out(Some{k}, ds, Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Prj.rest(Nv.Pend.some(ds)))))),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), hw)
    case PendSplit.con{+t0, +drest, +qa, _, _, +i1, +j, +i2, +a_s, +prest} Tuple{eds, Tuple{_, Tuple{ep, Tuple{ej, Tuple{ea, _}}}}}:
      %Equal.sym(List<&2, Nv.Pend>, ds, Con{Nv.Pend.arg{t0}, drest}, eds) :
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Prj.out(Some{k}, _, Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Prj.rest(Nv.Pend.some(_)))))),
          Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      run.prj.out.go(Nv.Term.out(sg, h, tn, Some{k}, None{}, Con{Nv.Pend.two{t0}, drest}), h, fd, s, k0, ns, sg, tn, k, t0, drest,
        qa, i1, j, i2, a_s, prest, env, n, bs, u, {==}, ej, ea, elen,
        Equal.trans(Fa.Sym, EnvAt(env, 1n), p_sym, Fa.Sym.list{i1, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}, Fa.Sym.list{i2, a_s, prest}}, e1, ep), henv, hbs)

def run.mat.out.go(oh: Nv.Out, om: Nv.Out, +k_m: List<&2, Word(8n)>, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +t0: Bool, +drest: List<&2, Nv.Pend>,
  +qa: Bk.Quan, +i1: Nat, +j: List<&2, Word(8n)>, +i2: Nat, +a_s: Fa.Sym, +prest: Fa.Sym,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  ej: {j == Cd0.Name.quan(Cd0.Quan.is_dead(qa)) : List<&2, Word(8n)>},
  ea: {a_s == BadSym() : Fa.Sym},
  +elen: {EnvLen(env) == 3n : Nat},
  +e1: {EnvAt(env, 1n) == Fa.Sym.list{i1, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}, Fa.Sym.list{i2, a_s, prest}} : Fa.Sym},
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Mat.out(Some{k}, Con{Nv.Pend.arg{t0}, drest}, Nv.Mode.one{}, k_m, oh, om))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match oh om:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +ds1 : List<&2, Nv.Pend> = Con{Nv.Pend.arg{t0}, drest}
      +s_j : Fa.Sym = Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}
      +s_tail : Fa.Sym = Fa.Sym.list{i2, a_s, prest}
      +env1 = Fa.Env.push(Fa.Env.push(env, s_j), s_tail)
      +elen1 = env.len.push2(env, s_j, s_tail, 3n, elen)
      +env2 = Fa.Env.push(Fa.Env.push(env1, a_s), prest)
      +e3_1 : {EnvAt(env1, 3n) == Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(Cd0.Quan.is_dead(qa))}) : Fa.Sym} =
        Equal.trans(Fa.Sym, EnvAt(env1, 3n), s_j, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(Cd0.Quan.is_dead(qa))}),
          (%elen : {EnvAt(env1, _) == s_j : Fa.Sym}; env.at.push2.fst(env, s_j, s_tail)),
          Equal.cong(List<&2, Word(8n)>, Fa.Sym, z => Fa.Sym.imm(Fl.Val.lab{z}), j, Cd0.Name.quan(Cd0.Quan.is_dead(qa)), ej))
      +e4_1 : {EnvAt(env1, 4n) == s_tail : Fa.Sym} = (%elen : {EnvAt(env1, 1n+_) == s_tail : Fa.Sym}; env.at.push2.snd(env, s_j, s_tail))
      +e5_2 : {EnvAt(env2, 5n) == BadSym() : Fa.Sym} =
        Equal.trans(Fa.Sym, EnvAt(env2, 5n), a_s, BadSym(), (%elen1 : {EnvAt(env2, _) == a_s : Fa.Sym}; env.at.push2.fst(env1, a_s, prest)), ea)
      +c_h = Nv.Code.trim(Some{k}, sh, sm, Nv.Atom.e(), 7n, Nv.Mat.hit(Nv.Mode.one{}, ds1), Cd0.Atom.loc{6n}, ch)
      +c_m = Nv.Code.trim(Some{k}, sm, sh, Nv.Atom.e(), 7n, Nv.Mat.miss(Nv.Mode.one{}, ds1), Nv.Atom.p(), cm)
      +c_mat : Cd0.Code = Cd0.Code.mat{Cd0.Atom.loc{5n}, k_m, c_h, c_m}
      +c_in = Nv.Code.expect(False{}, Cd0.Atom.loc{3n}, Cd0.Code.open{Cd0.Atom.loc{4n}, c_mat})
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Nv.Atom.p(), c_in}), Cd0.Code.open{Nv.Atom.p(), Who.Code.with(fd, c_in)}, code.with.open(fd, Nv.Atom.p(), c_in)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      %Equal.sym(Fa.Sym, EnvAt(env, 1n), Fa.Sym.list{i1, s_j, s_tail}, e1) :
        FlatRefOk(Fa.Flat.open(_, n, s1 => s2 => n2 => Fa.Code.flat(Who.Code.with(fd, c_in), Fa.Place{own_h, ns}, Fa.Env.push(Fa.Env.push(env, s1), s2), n2, bs, u)), sg, own_h, u)
      run.code.expect.ok(False{}, Cd0.Quan.is_dead(qa), fd, s, k0, ns, sg, Cd0.Code.open{Cd0.Atom.loc{4n}, c_mat}, env1, n, bs, u, e3_1, hbs,
        _ =>
          %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.open{Cd0.Atom.loc{4n}, c_mat}), Cd0.Code.open{Cd0.Atom.loc{4n}, Who.Code.with(fd, c_mat)}, code.with.open(fd, Cd0.Atom.loc{4n}, c_mat)) :
            FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env1, n, bs, u), sg, own_h, u)
          %Equal.sym(Fa.Sym, EnvAt(env1, 4n), s_tail, e4_1) :
            FlatRefOk(Fa.Flat.open(_, n, s1 => s2 => n2 => Fa.Code.flat(Who.Code.with(fd, c_mat), Fa.Place{own_h, ns}, Fa.Env.push(Fa.Env.push(env1, s1), s2), n2, bs, u)), sg, own_h, u)
          %Equal.sym(Cd0.Code, Who.Code.with(fd, c_mat), Cd0.Code.mat{Cd0.Atom.loc{5n}, k_m, Who.Code.with(fd, c_h), Who.Code.with(fd, c_m)}, code.with.mat(fd, Cd0.Atom.loc{5n}, k_m, c_h, c_m)) :
            FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env2, n, bs, u), sg, own_h, u)
          %Equal.sym(Fa.Sym, EnvAt(env2, 5n), BadSym(), e5_2) :
            FlatRefOk(Fa.Flat.mat(Fa.Sym.at(_), k_m, bs, u, z => Fa.Code.flat(Who.Code.with(fd, c_h), Fa.Place{own_h, ns}, env2, n, bs, u), z => Fa.Code.flat(Who.Code.with(fd, c_m), Fa.Place{own_h, ns}, env2, n, bs, u), z => Fa.Flat.or(Fa.Code.flat(Who.Code.with(fd, c_h), Fa.Place{own_h, ns}, env2, n, bs, u), bs2 => u2 => Fa.Code.flat(Who.Code.with(fd, c_m), Fa.Place{own_h, ns}, env2, n, bs2, u2), c1 => c2 => Fl.Code.mat{Fa.Sym.at(_), k_m, c1, c2})), sg, own_h, u)
          (K.le.refl(u), ({==}, hbs)))

def run.mat.step(sp: PendSplit, +k_m: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +e_trm: List<&2, Bk.Term>, +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +ds: List<&2, Nv.Pend>, +xs: List<&2, El.Arg>, +p_sym: Fa.Sym,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  hsp: PendSplitOk(sp, ds, xs, p_sym),
  hwaits: {El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k_m, h, m}, e_trm, xs)) == False{} : Bool},
  +elen: {EnvLen(env) == 3n : Nat}, +e1: {EnvAt(env, 1n) == p_sym : Fa.Sym},
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Mat.out(Some{k}, ds, Nv.Mat.mode(Nv.Pend.some(ds), Nv.Mat.fields(h)), k_m,
    Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Mat.hit(Nv.Mat.mode(Nv.Pend.some(ds), Nv.Mat.fields(h)), Nv.Pend.some(ds))),
    Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(Nv.Mat.mode(Nv.Pend.some(ds), Nv.Mat.fields(h)), Nv.Pend.some(ds)))))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match sp hsp:
    case PendSplit.nil{} Tuple{_, ex_nil}:
      +hw : {El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k_m, h, m}, e_trm, Nil{})) == False{} : Bool} =
        (%ex_nil : {El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k_m, h, m}, e_trm, _)) == False{} : Bool}; hwaits)
      K.ft(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Mat.out(Some{k}, ds, Nv.Mat.mode(Nv.Pend.some(ds), Nv.Mat.fields(h)), k_m,
        Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Mat.hit(Nv.Mat.mode(Nv.Pend.some(ds), Nv.Mat.fields(h)), Nv.Pend.some(ds))),
        Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(Nv.Mat.mode(Nv.Pend.some(ds), Nv.Mat.fields(h)), Nv.Pend.some(ds)))))),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), hw)
    case PendSplit.con{+t0, +drest, +qa, _, _, +i1, +j, +i2, +a_s, +prest} Tuple{eds, Tuple{_, Tuple{ep, Tuple{ej, Tuple{ea, _}}}}}:
      %Equal.sym(List<&2, Nv.Pend>, ds, Con{Nv.Pend.arg{t0}, drest}, eds) :
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Mat.out(Some{k}, _, Nv.Mat.mode(Nv.Pend.some(_), Nv.Mat.fields(h)), k_m,
          Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Mat.hit(Nv.Mat.mode(Nv.Pend.some(_), Nv.Mat.fields(h)), Nv.Pend.some(_))),
          Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(Nv.Mat.mode(Nv.Pend.some(_), Nv.Mat.fields(h)), Nv.Pend.some(_)))))),
          Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      run.mat.out.go(
        Nv.Term.out(sg, h, tn, Some{k}, None{}, drest),
        Nv.Term.out(sg, m, tn, Some{k}, None{}, Con{Nv.Pend.arg{t0}, drest}),
        k_m, fd, s, k0, ns, sg, k, t0, drest, qa, i1, j, i2, a_s, prest, env, n, bs, u, ej, ea, elen,
        Equal.trans(Fa.Sym, EnvAt(env, 1n), p_sym, Fa.Sym.list{i1, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}, Fa.Sym.list{i2, a_s, prest}}, e1, ep), hbs)

def run.efq.step(sp: PendSplit, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +e_trm: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +ds: List<&2, Nv.Pend>, +xs: List<&2, El.Arg>, +p_sym: Fa.Sym,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  hsp: PendSplitOk(sp, ds, xs, p_sym),
  hwaits: {El.Eval.waits(El.Eval.walk(Bk.Term.Efq{}, e_trm, xs)) == False{} : Bool},
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Fun.out(ds, Some{k}, False{}, Nil{}, Cd0.Code.stuck{}))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match sp hsp:
    case PendSplit.nil{} Tuple{_, ex_nil}:
      +hw : {El.Eval.waits(El.Eval.walk(Bk.Term.Efq{}, e_trm, Nil{})) == False{} : Bool} =
        (%ex_nil : {El.Eval.waits(El.Eval.walk(Bk.Term.Efq{}, e_trm, _)) == False{} : Bool}; hwaits)
      K.ft(FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Fun.out(ds, Some{k}, False{}, Nil{}, Cd0.Code.stuck{}))),
        Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u), hw)
    case PendSplit.con{+t0, +drest, _, _, _, _, _, _, _, _} Tuple{eds, _}:
      %Equal.sym(List<&2, Nv.Pend>, ds, Con{Nv.Pend.arg{t0}, drest}, eds) :
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Fun.out(_, Some{k}, False{}, Nil{}, Cd0.Code.stuck{}))),
          Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      %Equal.sym(Cd0.Code, Who.Code.with(fd, Cd0.Code.stuck{}), Cd0.Code.stuck{}, code.with.stuck(fd)) :
        FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      (K.le.refl(u), ({==}, hbs))

def ops.enter.eq(ot: Nv.Ops, +k: List<&2, Word(8n)>, ds: List<&2, Nv.Pend>, +p: Cd0.Atom, +cf: Cd0.Code) ->
  {Nv.Ops.enter(Some{k}, ot, ds, p, cf) == Nv.Ops.code(Ops.ops(ot), Cd0.Code.cut{[Ops.a(ot), p, Nv.Atom.all()], cf}) : Cd0.Code}:
  match ot ds:
    case Nv.Ops{_, _, _} Nil{}:
      {==}
    case Nv.Ops{_, _, _} Con{_, _}:
      {==}

def ops.ref_ok.a(o: Nv.Ops, +sg: Nm.Trie<Nv.Sig>, h: {OpsRefOk(o, sg) == True{} : Bool}) -> {Cd0AtomRefOk(Ops.a(o), sg) == True{} : Bool}:
  match o h:
    case Nv.Ops{+ops, +a, _} h0:
      K.and.r(OpsListRefOk(ops, sg), Cd0AtomRefOk(a, sg), h0)

def run.call_arg.enter(+fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +dead: Bool, +sf: List<&2, Bool>, +v_mask: List<&2, Bool>, +t1: Bool, +ds: List<&2, Nv.Pend>, +cf: Cd0.Code,
  +o_e: Nv.Ops, +env0: Fa.Env(), +n0: Nat, +bs0: List<&2, Fl.Block>, +u0: Nat,
  +env1: Fa.Env(), +e_sym: Fa.Sym, +p_sym: Fa.Sym, +all_sym: Fa.Sym,
  +elen1: {EnvLen(env1) == Ops.n(o_e) : Nat},
  +hm3: Le(3n, Ops.n(o_e)),
  +ex: {Fa.Env.sym(env1, Ops.a(o_e)) == BadSym() : Fa.Sym},
  +e0_1: {EnvAt(env1, 0n) == e_sym : Fa.Sym},
  +e1_1: {EnvAt(env1, 1n) == p_sym : Fa.Sym},
  +e2_1: {EnvAt(env1, 2n) == all_sym : Fa.Sym},
  hbl: BadList(CountTrue(Nv.Mask.or(sf, v_mask)), e_sym),
  +henv1: EnvRefOk(env1, sg, Nt.Home.def{s, k0}, u0),
  hops1: OpsCont(Ops.ops(o_e), fd, s, k0, ns, sg, env0, n0, bs0, u0, env1, n0),
  ih: @+env3: Fa.Env() -> @+n3: Nat -> @+e_sym3: Fa.Sym -> @+i_a: Nat -> @+i_b: Nat ->
    {EnvLen(env3) == 3n : Nat} ->
    {EnvAt(env3, 0n) == e_sym3 : Fa.Sym} ->
    {EnvAt(env3, 1n) == Fa.Sym.list{i_b, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead)}), Fa.Sym.list{i_a, BadSym(), p_sym}} : Fa.Sym} ->
    {EnvAt(env3, 2n) == all_sym : Fa.Sym} ->
    BadList(CountTrue(sf), e_sym3) ->
    EnvRefOk(env3, sg, Nt.Home.def{s, k0}, u0) ->
    FlatRefOk(Fa.Code.flat(Who.Code.with(fd, cf), Fa.Place{Nt.Home.def{s, k0}, ns}, env3, n3, bs0, u0), sg, Nt.Home.def{s, k0}, u0)) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Call.arg.enter(Some{k}, Nv.Ops{Ops.ops(o_e), Nv.Atom.p(), Ops.n(o_e)}, dead, sf, v_mask, Ops.a(o_e), Con{Nv.Pend.arg{t1}, ds}, cf)),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env0, n0, bs0, u0), sg, Nt.Home.def{s, k0}, u0):
  +own_h : Nt.Home = Nt.Home.def{s, k0}
  +m1 = Ops.n(o_e)
  +x_a = Ops.a(o_e)
  +he_ok : {SymRefOk(e_sym, sg, own_h, u0) == True{} : Bool} =
    (%e0_1 : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env1, 0n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv1))
  +hp_ok : {SymRefOk(p_sym, sg, own_h, u0) == True{} : Bool} =
    (%e1_1 : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env1, 1n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv1))
  +hall_ok : {SymRefOk(all_sym, sg, own_h, u0) == True{} : Bool} =
    (%e2_1 : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env1, 2n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv1))
  +hx_ok : {SymRefOk(Fa.Env.sym(env1, x_a), sg, own_h, u0) == True{} : Bool} =
    (%Equal.sym(Fa.Sym, Fa.Env.sym(env1, x_a), BadSym(), ex) : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; {==})
  +hp1_ok : {SymRefOk(EnvAt(env1, 1n), sg, own_h, u0) == True{} : Bool} =
    (%Equal.sym(Fa.Sym, EnvAt(env1, 1n), p_sym, e1_1) : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; hp_ok)
  +sp1 : Fa.Sym = Fa.Sym.list{n0, Fa.Env.sym(env1, x_a), EnvAt(env1, 1n)}
  +hsp1_ok = K.and.i(SymRefOk(Fa.Env.sym(env1, x_a), sg, own_h, u0), SymRefOk(EnvAt(env1, 1n), sg, own_h, u0), hx_ok, hp1_ok)
  +env2 = Fa.Env.push(env1, sp1)
  +henv2 = La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env1, sp1, hsp1_ok, henv1)
  +elen2 : {EnvLen(env2) == 1n+m1 : Nat} =
    Equal.trans(Nat, EnvLen(env2), 1n+EnvLen(env1), 1n+m1, env.len.push(env1, sp1), Equal.cong(Nat, Nat, z => 1n+z, EnvLen(env1), m1, elen1))
  +em1_2 : {EnvAt(env2, m1) == sp1 : Fa.Sym} = (%elen1 : {EnvAt(env2, _) == sp1 : Fa.Sym}; env.at.push(env1, sp1))
  +hsp1_2_ok : {SymRefOk(EnvAt(env2, m1), sg, own_h, u0) == True{} : Bool} =
    (%Equal.sym(Fa.Sym, EnvAt(env2, m1), sp1, em1_2) : {SymRefOk(_, sg, own_h, u0) == True{} : Bool}; hsp1_ok)
  +sp2 : Fa.Sym = Fa.Sym.list{1n+n0, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead)}), EnvAt(env2, m1)}
  +env3 = Fa.Env.push(env2, sp2)
  +henv3 = La.push(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env2, sp2, hsp1_2_ok, henv2)
  +elen3 : {EnvLen(env3) == 2n+m1 : Nat} =
    Equal.trans(Nat, EnvLen(env3), 1n+EnvLen(env2), 2n+m1, env.len.push(env2, sp2), Equal.cong(Nat, Nat, z => 1n+z, EnvLen(env2), 1n+m1, elen2))
  +hlt0_1 : {Nat.is_lt(0n, EnvLen(env1)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env1), m1, elen1) : {Nat.is_lt(0n, _) == True{} : Bool}; K.lt.le.lt(0n, 3n, m1, {==}, hm3))
  +hlt2_1 : {Nat.is_lt(2n, EnvLen(env1)) == True{} : Bool} = (%Equal.sym(Nat, EnvLen(env1), m1, elen1) : {Nat.is_lt(2n, _) == True{} : Bool}; K.lt.le.lt(2n, 3n, m1, {==}, hm3))
  +e0_3 : {EnvAt(env3, 0n) == e_sym : Fa.Sym} =
    Equal.trans(Fa.Sym, EnvAt(env3, 0n), EnvAt(env1, 0n), e_sym, env.at.push2.old(env1, sp1, sp2, 0n, hlt0_1), e0_1)
  +e2_3 : {EnvAt(env3, 2n) == all_sym : Fa.Sym} =
    Equal.trans(Fa.Sym, EnvAt(env3, 2n), EnvAt(env1, 2n), all_sym, env.at.push2.old(env1, sp1, sp2, 2n, hlt2_1), e2_1)
  +ep2_eq : {EnvAt(env3, 1n+m1) == Fa.Sym.list{1n+n0, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead)}), Fa.Sym.list{n0, BadSym(), p_sym}} : Fa.Sym} =
    Equal.trans(Fa.Sym, EnvAt(env3, 1n+m1), sp2, Fa.Sym.list{1n+n0, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead)}), Fa.Sym.list{n0, BadSym(), p_sym}},
      (%elen2 : {EnvAt(env3, _) == sp2 : Fa.Sym}; env.at.push(env2, sp2)),
      Equal.cong(Fa.Sym, Fa.Sym, z => Fa.Sym.list{1n+n0, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead)}), z}, EnvAt(env2, m1), Fa.Sym.list{n0, BadSym(), p_sym},
        Equal.trans(Fa.Sym, EnvAt(env2, m1), sp1, Fa.Sym.list{n0, BadSym(), p_sym}, em1_2,
          Equal.trans(Fa.Sym, Fa.Sym.list{n0, Fa.Env.sym(env1, x_a), EnvAt(env1, 1n)}, Fa.Sym.list{n0, BadSym(), EnvAt(env1, 1n)}, Fa.Sym.list{n0, BadSym(), p_sym},
            Equal.cong(Fa.Sym, Fa.Sym, z => Fa.Sym.list{n0, z, EnvAt(env1, 1n)}, Fa.Env.sym(env1, x_a), BadSym(), ex),
            Equal.cong(Fa.Sym, Fa.Sym, z => Fa.Sym.list{n0, BadSym(), z}, EnvAt(env1, 1n), p_sym, e1_1)))))
  hops3 = ops_cont.con(Nv.Atom.flag(dead), Cd0.Atom.loc{m1}, Con{Nv.Op.con{x_a, Nv.Atom.p()}, Ops.ops(o_e)},
    fd, s, k0, ns, sg, env0, n0, bs0, u0, env2, 1n+n0, {==}, hsp1_2_ok,
    ops_cont.con(x_a, Nv.Atom.p(), Ops.ops(o_e), fd, s, k0, ns, sg, env0, n0, bs0, u0, env1, n0, hx_ok, hp1_ok, hops1))
  +c_trim = Nv.Code.trim(Some{k}, sf, v_mask, Nv.Atom.e(), 2n+m1, Con{Nv.Pend.arg{t1}, ds}, Cd0.Atom.loc{1n+m1}, cf)
  +hgoal : FlatRefOk(Fa.Code.flat(Who.Code.with(fd, c_trim), Fa.Place{own_h, ns}, env3, 2n+n0, bs0, u0), sg, own_h, u0) =
    ops.trim.go.bad(sf, v_mask, Nv.Mask.gone(sf, v_mask), Nv.Atom.e(), e_sym, 2n+m1, Nil{}, Nil{},
      fd, s, k0, ns, sg, env3, 2n+n0, bs0, u0, env3, 2n+n0, 1n+m1,
      {==}, hbl, e0_3, he_ok, Unit{}, {==}, elen3,
      K.le.lt(1n+m1, 2n+m1, K.le.refl(2n+m1)),
      K.lt.le.lt(2n, 3n, 2n+m1, {==}, K.le.succ(3n, 1n+m1, K.le.succ(3n, m1, hm3))),
      {==}, {==}, henv3, c => hc => hc,
      FlatRefOk(Fa.Code.flat(Who.Code.with(fd, c_trim), Fa.Place{own_h, ns}, env3, 2n+n0, bs0, u0), sg, own_h, u0),
      +env4 => +n4 => hbl4 => ekeep4 => e24 => +henv4 => hops4 =>
        +ot = Nv.Ops.trim(sf, v_mask, Nv.Atom.e(), 2n+m1, Nil{})
        +a_out = Ops.a(ot)
        +c_cut : Cd0.Code = Cd0.Code.cut{[a_out, Cd0.Atom.loc{1n+m1}, Nv.Atom.all()], cf}
        +es_out = Fa.Env.sym(env4, a_out)
        +env5 = env.cut3(a_out, Cd0.Atom.loc{1n+m1}, Nv.Atom.all(), env4)
        +ha_ok : {SymRefOk(es_out, sg, own_h, u0) == True{} : Bool} =
          env.sym.ref_ok(env4, a_out, sg, own_h, u0, henv4,
            ops.ref_ok.a(ot, sg,
              ops.trim.go.ref_ok(sf, v_mask, Nv.Mask.gone(sf, v_mask), Nv.Atom.e(), 2n+m1, Nil{}, Nil{}, sg, {==}, {==}, {==})))
        +ep_4 : {EnvAt(env4, 1n+m1) == Fa.Sym.list{1n+n0, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead)}), Fa.Sym.list{n0, BadSym(), p_sym}} : Fa.Sym} =
          Equal.trans(Fa.Sym, EnvAt(env4, 1n+m1), EnvAt(env3, 1n+m1), Fa.Sym.list{1n+n0, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead)}), Fa.Sym.list{n0, BadSym(), p_sym}}, ekeep4, ep2_eq)
        +ea_4 : {EnvAt(env4, 2n) == all_sym : Fa.Sym} =
          Equal.trans(Fa.Sym, EnvAt(env4, 2n), EnvAt(env3, 2n), all_sym, e24, e2_3)
        +henv5 = env.cut3.ok(a_out, Cd0.Atom.loc{1n+m1}, Nv.Atom.all(), env4, sg, own_h, u0, ha_ok,
          La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env4, 1n+m1, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv4),
          La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u0) == True{} : Bool}, env4, 2n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv4))
        +h5 : FlatRefOk(Fa.Code.flat(Who.Code.with(fd, c_cut), Fa.Place{own_h, ns}, env4, n4, bs0, u0), sg, own_h, u0) =
          (%Equal.sym(Cd0.Code, Who.Code.with(fd, c_cut), Cd0.Code.cut{[a_out, Cd0.Atom.loc{1n+m1}, Nv.Atom.all()], Who.Code.with(fd, cf)},
            code.with.cut(fd, [a_out, Cd0.Atom.loc{1n+m1}, Nv.Atom.all()], cf)) :
            FlatRefOk(Fa.Code.flat(_, Fa.Place{own_h, ns}, env4, n4, bs0, u0), sg, own_h, u0);
           ih(env5, n4, es_out, n0, 1n+n0, {==}, {==}, ep_4, ea_4, hbl4, henv5))
        %Equal.sym(Cd0.Code, Nv.Ops.enter(Some{k}, ot, Con{Nv.Pend.arg{t1}, ds}, Cd0.Atom.loc{1n+m1}, cf),
          Nv.Ops.code(Ops.ops(ot), c_cut), ops.enter.eq(ot, k, Con{Nv.Pend.arg{t1}, ds}, Cd0.Atom.loc{1n+m1}, cf)) :
          FlatRefOk(Fa.Code.flat(Who.Code.with(fd, _), Fa.Place{own_h, ns}, env3, 2n+n0, bs0, u0), sg, own_h, u0)
        hops4(c_cut, h5))
  hops3(c_trim, hgoal)

def mask.or.nil_r(a: List<&2, Bool>) -> {Nv.Mask.or(a, Nil{}) == a : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def call.arg.found.eq(o_e: Nv.Ops, +k: List<&2, Word(8n)>, +dead: Bool, +sf: List<&2, Bool>, +v_mask: List<&2, Bool>, +t1: Bool,
  +ds: List<&2, Nv.Pend>, +cf: Cd0.Code,
  ep1: {Nv.Pend.args(ds) == ds : List<&2, Nv.Pend>},
  ep2: {Nv.Pend.args.ops(ds, Nv.Atom.p(), Ops.n(o_e), Ops.ops(o_e)) == Nv.Ops{Ops.ops(o_e), Nv.Atom.p(), Ops.n(o_e)} : Nv.Ops}) ->
  {Nv.Call.arg.found(Some{k}, o_e, dead, sf, v_mask, t1, ds, cf) ==
   Nv.Call.arg.enter(Some{k}, Nv.Ops{Ops.ops(o_e), Nv.Atom.p(), Ops.n(o_e)}, dead, sf, v_mask, Ops.a(o_e), Con{Nv.Pend.arg{t1}, ds}, cf) : Cd0.Code}:
  match o_e ep2:
    case Nv.Ops{+ops, +x, +m} ep20:
      %Equal.sym(Nv.Ops, Nv.Pend.args.ops(ds, Nv.Atom.p(), m, ops), Nv.Ops{ops, Nv.Atom.p(), m}, ep20) :
        {Nv.Call.arg.enter(Some{k}, _, dead, sf, v_mask, x, Con{Nv.Pend.arg{t1}, Nv.Pend.args(ds)}, cf) ==
         Nv.Call.arg.enter(Some{k}, Nv.Ops{ops, Nv.Atom.p(), m}, dead, sf, v_mask, x, Con{Nv.Pend.arg{t1}, ds}, cf) : Cd0.Code}
      %Equal.sym(List<&2, Nv.Pend>, Nv.Pend.args(ds), ds, ep1) :
        {Nv.Call.arg.enter(Some{k}, Nv.Ops{ops, Nv.Atom.p(), m}, dead, sf, v_mask, x, Con{Nv.Pend.arg{t1}, _}, cf) ==
         Nv.Call.arg.enter(Some{k}, Nv.Ops{ops, Nv.Atom.p(), m}, dead, sf, v_mask, x, Con{Nv.Pend.arg{t1}, ds}, cf) : Cd0.Code}
      {==}

def run.call_arg.v(v_opt: Maybe<&2, Nat>, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +k: List<&2, Word(8n)>, +dead: Bool, +sf: List<&2, Bool>, +t1: Bool, +ds: List<&2, Nv.Pend>, +xs: List<&2, El.Arg>, +cf: Cd0.Code,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +e_sym: Fa.Sym, +p_sym: Fa.Sym, +all_sym: Fa.Sym,
  +hpb: PendBad(ds, xs, p_sym),
  +hbl: BadList(CountTrue(Nv.Call.arg.needs(v_opt, sf)), e_sym),
  +elen: {EnvLen(env) == 3n : Nat},
  +e0: {EnvAt(env, 0n) == e_sym : Fa.Sym},
  +e1: {EnvAt(env, 1n) == p_sym : Fa.Sym},
  +e2: {EnvAt(env, 2n) == all_sym : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u),
  ih: @+env3: Fa.Env() -> @+n3: Nat -> @+e_sym3: Fa.Sym -> @+i_a: Nat -> @+i_b: Nat ->
    {EnvLen(env3) == 3n : Nat} ->
    {EnvAt(env3, 0n) == e_sym3 : Fa.Sym} ->
    {EnvAt(env3, 1n) == Fa.Sym.list{i_b, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead)}), Fa.Sym.list{i_a, BadSym(), p_sym}} : Fa.Sym} ->
    {EnvAt(env3, 2n) == all_sym : Fa.Sym} ->
    BadList(CountTrue(sf), e_sym3) ->
    EnvRefOk(env3, sg, Nt.Home.def{s, k0}, u) ->
    FlatRefOk(Fa.Code.flat(Who.Code.with(fd, cf), Fa.Place{Nt.Home.def{s, k0}, ns}, env3, n3, bs, u), sg, Nt.Home.def{s, k0}, u)) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Call.arg.code(Some{k}, v_opt, dead, sf, t1, ds, cf)),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match v_opt hbl:
    case None{} hbl0:
      +o_e : Nv.Ops = Nv.Ops{Nil{}, Cd0.Atom.bad{}, 3n}
      +ef = call.arg.found.eq(o_e, k, dead, sf, Nil{}, t1, ds, cf, pend_bad.args(ds, xs, p_sym, hpb), pend_bad.args_ops(ds, xs, p_sym, Nv.Atom.p(), 3n, Nil{}, hpb))
      %Equal.sym(Cd0.Code, Nv.Call.arg.found(Some{k}, o_e, dead, sf, Nil{}, t1, ds, cf),
        Nv.Call.arg.enter(Some{k}, Nv.Ops{Nil{}, Nv.Atom.p(), 3n}, dead, sf, Nil{}, Cd0.Atom.bad{}, Con{Nv.Pend.arg{t1}, ds}, cf), ef) :
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, _), Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u)
      run.call_arg.enter(fd, s, k0, ns, sg, k, dead, sf, Nil{}, t1, ds, cf, o_e, env, n, bs, u, env, e_sym, p_sym, all_sym,
        elen, {==}, {==}, e0, e1, e2,
        (%Equal.sym(List<&2, Bool>, Nv.Mask.or(sf, Nil{}), sf, mask.or.nil_r(sf)) : BadList(CountTrue(_), e_sym); hbl0), henv, c => hc => hc, ih)
    case Some{+i} +hbl0:
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +one = Nv.Mask.one(i)
      +o_e = Nv.Ops.entry(Nv.Mask.rank(sf, i), Nv.Atom.e(), 3n, Nil{})
      +ef = call.arg.found.eq(o_e, k, dead, sf, one, t1, ds, cf, pend_bad.args(ds, xs, p_sym, hpb), pend_bad.args_ops(ds, xs, p_sym, Nv.Atom.p(), Ops.n(o_e), Ops.ops(o_e), hpb))
      +he_ok : {SymRefOk(e_sym, sg, own_h, u) == True{} : Bool} =
        (%e0 : {SymRefOk(_, sg, own_h, u) == True{} : Bool}; La.at(Fa.Sym, z => {SymRefOk(z, sg, own_h, u) == True{} : Bool}, env, 0n, Fa.Sym.imm(Fl.Val.nil{}), {==}, henv))
      %Equal.sym(Cd0.Code, Nv.Call.arg.found(Some{k}, o_e, dead, sf, one, t1, ds, cf),
        Nv.Call.arg.enter(Some{k}, Nv.Ops{Ops.ops(o_e), Nv.Atom.p(), Ops.n(o_e)}, dead, sf, one, Ops.a(o_e), Con{Nv.Pend.arg{t1}, ds}, cf), ef) :
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, _), Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
      ops.entry.bad(Nv.Mask.rank(sf, i), CountTrue(Nv.Mask.or(sf, one)), Nv.Atom.e(), e_sym, 3n, Nil{},
        fd, s, k0, ns, sg, env, n, bs, u, env, n, mask.rank.lt(sf, i), hbl0, e0, elen, {==}, {==}, {==}, {==}, henv, he_ok, c => hc => hc,
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Call.arg.enter(Some{k}, Nv.Ops{Ops.ops(o_e), Nv.Atom.p(), Ops.n(o_e)}, dead, sf, one, Ops.a(o_e), Con{Nv.Pend.arg{t1}, ds}, cf)),
          Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u),
        +env1 => elen1 => hm3_1 => ex1 => e0_1 => e1_1 => e2_1 => henv1 => hops1 =>
          run.call_arg.enter(fd, s, k0, ns, sg, k, dead, sf, one, t1, ds, cf, o_e, env, n, bs, u, env1, e_sym, p_sym, all_sym,
            elen1, hm3_1, ex1,
            Equal.trans(Fa.Sym, EnvAt(env1, 0n), EnvAt(env, 0n), e_sym, e0_1, e0),
            Equal.trans(Fa.Sym, EnvAt(env1, 1n), EnvAt(env, 1n), p_sym, e1_1, e1),
            Equal.trans(Fa.Sym, EnvAt(env1, 2n), EnvAt(env, 2n), all_sym, e2_1, e2),
            hbl0, henv1, hops1, ih))

def CallArgIsVar(o: Nv.Call, tk: Bool, x: Bk.Term) -> Data:
  match o:
    case Nv.Call.arg{_, _}:
      K.P2({tk == True{} : Bool}, Sigma<&2, &2, Nat, v_idx => {x == Bk.Term.Var{v_idx} : Bk.Term}>)
    case Nv.Call.run{}:
      Unit

def call.mode.raw.var(raw_ok: Bool, +v: Maybe<&2, Nat>, +v_idx: Nat) ->
  CallArgIsVar(Nv.Call.mode.raw(raw_ok, v), True{}, Bk.Term.Var{v_idx}):
  match raw_ok:
    case True{}:
      ({==}, (v_idx, {==}))
    case False{}:
      Unit{}

def call.mode.var.is_var(+raw_ok: Bool, +v_idx: Nat, t: Maybe<&2, Bool>) ->
  CallArgIsVar(Nv.Call.mode.var(raw_ok, v_idx, t), True{}, Bk.Term.Var{v_idx}):
  match t:
    case Some{False{}}:
      ({==}, (v_idx, {==}))
    case Some{True{}}:
      call.mode.raw.var(raw_ok, Some{v_idx}, v_idx)
    case None{}:
      call.mode.raw.var(raw_ok, None{}, v_idx)

def call.mode.arg_is_var(tk: Bool, +raw_ok: Bool, x: Bk.Term, +tn: List<&2, Bool>) ->
  CallArgIsVar(Nv.Call.mode(tk, raw_ok, x, tn), tk, x):
  match tk x:
    case True{} Bk.Term.Var{+v_idx}:
      call.mode.var.is_var(raw_ok, v_idx, List.get(&2, Bool, tn, v_idx))
    case False{} _:
      Unit{}
    case True{} Bk.Term.Ref{_}:
      Unit{}
    case True{} Bk.Term.Ann{_, _}:
      Unit{}
    case True{} Bk.Term.Let{_, _, _}:
      Unit{}
    case True{} Bk.Term.Min{_, _}:
      Unit{}
    case True{} Bk.Term.Lam{_, _}:
      Unit{}
    case True{} Bk.Term.App{_, _, _}:
      Unit{}
    case True{} Bk.Term.Tup{_, _, _}:
      Unit{}
    case True{} Bk.Term.Prj{_}:
      Unit{}
    case True{} Bk.Term.Mat{_, _, _}:
      Unit{}
    case True{} Bk.Term.Efq{}:
      Unit{}
    case True{} Bk.Term.Lab{_}:
      Unit{}
    case True{} Bk.Term.Rfl{}:
      Unit{}
    case True{} Bk.Term.Rwt{_, _, _}:
      Unit{}
    case True{} Bk.Term.Typ{_}:
      Unit{}
    case True{} Bk.Term.All{_, _, _}:
      Unit{}
    case True{} Bk.Term.Sig{_, _, _}:
      Unit{}
    case True{} Bk.Term.Enu{_}:
      Unit{}
    case True{} Bk.Term.Eql{_, _, _}:
      Unit{}

def call.arg.out.some.code(ds: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +s: List<&2, Bool>, +c: Cd0.Code) ->
  {Nv.Out.code(Nv.Call.arg.out(ds, Some{k}, s, c)) == c : Cd0.Code}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def run.app.step(o: Nv.Call, of: Nv.Out, ox: Nv.Out,
  +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +tk: Bool,
  +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +e_trm: List<&2, Bk.Term>, +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +ds: List<&2, Nv.Pend>, +xs: List<&2, El.Arg>,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +e_sym: Fa.Sym, +p_sym: Fa.Sym, +all_sym: Fa.Sym,
  harg: CallArgIsVar(o, tk, x),
  etk_hd: {tk == El.Term.takes(El.Term.head(f)) : Bool},
  eof: {Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, Some{k}), Some{tk}, Nv.Call.args(o, ds)) == of : Nv.Out},
  hof: OutRefOk(of, sg, Nv.Call.in_tree(o, Some{k})),
  hox: OutRefOk(ox, sg, None{}),
  +hvars: {AllVars(e_trm) == True{} : Bool},
  +hpb: PendBad(ds, xs, p_sym),
  hbl: BadList(CountTrue(Out.s(Nv.App.out(Some{k}, o, Cd0.Quan.is_dead(q), ds, of, ox))), e_sym),
  hwaits: {El.Eval.waits(El.Eval.walk(Bk.Term.App{q, f, x}, e_trm, xs)) == False{} : Bool},
  +elen: {EnvLen(env) == 3n : Nat},
  +e0: {EnvAt(env, 0n) == e_sym : Fa.Sym},
  +e1: {EnvAt(env, 1n) == p_sym : Fa.Sym},
  +e2: {EnvAt(env, 2n) == all_sym : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u),
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool},
  ih: @+t1: Bool -> @+xs2: List<&2, El.Arg> -> @+env3: Fa.Env() -> @+n3: Nat -> @+e_sym3: Fa.Sym -> @+p_sym3: Fa.Sym ->
    {El.Eval.waits(El.Eval.walk(f, e_trm, xs2)) == False{} : Bool} ->
    {EnvLen(env3) == 3n : Nat} ->
    {EnvAt(env3, 0n) == e_sym3 : Fa.Sym} ->
    {EnvAt(env3, 1n) == p_sym3 : Fa.Sym} ->
    {EnvAt(env3, 2n) == all_sym : Fa.Sym} ->
    BadList(CountTrue(Out.s(Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{t1}, ds}))), e_sym3) ->
    PendBad(Con{Nv.Pend.arg{t1}, ds}, xs2, p_sym3) ->
    EnvRefOk(env3, sg, Nt.Home.def{s, k0}, u) ->
    FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{t1}, ds}))),
      Fa.Place{Nt.Home.def{s, k0}, ns}, env3, n3, bs, u), sg, Nt.Home.def{s, k0}, u)) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.App.out(Some{k}, o, Cd0.Quan.is_dead(q), ds, of, ox))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match o of ox harg eof hof hox hbl:
    case Nv.Call.run{} Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _} _ _ Tuple{hcf, Tuple{_, Tuple{haf, hp}}} Tuple{hcx, Tuple{hrx, _}} _:
      +dead = Cd0.Quan.is_dead(q)
      +cr = Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx))
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, cr), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, cr, sg, None{},
          call.run.out.ref_ok(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), sg, hp, hcf, haf, code.pick.ref_ok(dead, cx, rx, sg, None{}, hcx, hrx))), henv, hbs)
    case Nv.Call.arg{+v_opt, +t1} Nv.Out{+sf, +cf, +rf, +af, +pf} _ Tuple{etk_t, Tuple{+v_idx, ex}} eof0 _ _ hbl0:
      +dead = Cd0.Quan.is_dead(q)
      +own_h : Nt.Home = Nt.Home.def{s, k0}
      +etk_true : {El.Term.takes(El.Term.head(f)) == True{} : Bool} =
        Equal.trans(Bool, El.Term.takes(El.Term.head(f)), tk, True{}, Equal.sym(Bool, tk, El.Term.takes(El.Term.head(f)), etk_hd), etk_t)
      +hw1 : {El.Eval.waits(El.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{v_idx}}, e_trm, xs)) == False{} : Bool} =
        (%ex : {El.Eval.waits(El.Eval.walk(Bk.Term.App{q, f, _}, e_trm, xs)) == False{} : Bool}; hwaits)
      +hw_f : {El.Eval.waits(El.Eval.walk(f, e_trm, Con{El.Arg{q, El.Env.sub(e_trm, v_idx)}, xs})) == False{} : Bool} =
        (%etk_true :
          {El.Eval.waits(El.Eval.walk.app(_, El.Eval.walk(f, e_trm, Con{El.Arg{q, El.Env.sub(e_trm, v_idx)}, xs}), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v_idx}}, e_trm, 0n)))) == False{} : Bool}; hw1)
      env.sub.var(e_trm, v_idx, hvars,
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Call.arg.out(ds, Some{k}, Nv.Call.arg.needs(v_opt, sf), Nv.Call.arg.code(Some{k}, v_opt, dead, sf, t1, ds, cf)))),
          Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u),
        +j_v => +esub =>
          +hw_fv : {El.Eval.waits(El.Eval.walk(f, e_trm, Con{El.Arg{q, Bk.Term.Var{j_v}}, xs})) == False{} : Bool} =
            (%esub :
              {El.Eval.waits(El.Eval.walk(f, e_trm, Con{El.Arg{q, _}, xs})) == False{} : Bool}; hw_f)
          +ep_args = pend_bad.args(ds, xs, p_sym, hpb)
          +eof1 : {Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{t1}, ds}) == Nv.Out{sf, cf, rf, af, pf} : Nv.Out} =
            (%ep_args :
              {Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{t1}, _}) == Nv.Out{sf, cf, rf, af, pf} : Nv.Out}; eof0)
          +ec_f : {Nv.Out.code(Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{t1}, ds})) == cf : Cd0.Code} =
            Equal.cong(Nv.Out, Cd0.Code, z => Nv.Out.code(z), Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{t1}, ds}), Nv.Out{sf, cf, rf, af, pf}, eof1)
          +es_f : {Out.s(Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{t1}, ds})) == sf : List<&2, Bool>} =
            Equal.cong(Nv.Out, List<&2, Bool>, z => Out.s(z), Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{t1}, ds}), Nv.Out{sf, cf, rf, af, pf}, eof1)
          +c_arg = Nv.Call.arg.code(Some{k}, v_opt, dead, sf, t1, ds, cf)
          +s_arg = Nv.Call.arg.needs(v_opt, sf)
          +hbl1 : BadList(CountTrue(s_arg), e_sym) =
            (%call.arg.out.s(ds, Some{k}, s_arg, c_arg) :
              BadList(CountTrue(_), e_sym); hbl0)
          %Equal.sym(Cd0.Code, Nv.Out.code(Nv.Call.arg.out(ds, Some{k}, s_arg, c_arg)), c_arg, call.arg.out.some.code(ds, k, s_arg, c_arg)) :
            FlatRefOk(Fa.Code.flat(Who.Code.with(fd, _), Fa.Place{own_h, ns}, env, n, bs, u), sg, own_h, u)
          run.call_arg.v(v_opt, fd, s, k0, ns, sg, k, dead, sf, t1, ds, xs, cf, env, n, bs, u, e_sym, p_sym, all_sym, hpb, hbl1, elen, e0, e1, e2, henv,
            +env3 => +n3 => +es3 => +ia => +ib => el3 => e03 => e13 => e23 => hbl3 => henv3 =>
              %ec_f : FlatRefOk(Fa.Code.flat(Who.Code.with(fd, _), Fa.Place{own_h, ns}, env3, n3, bs, u), sg, own_h, u)
              ih(t1, Con{El.Arg{q, Bk.Term.Var{j_v}}, xs}, env3, n3, es3,
                Fa.Sym.list{ib, Fa.Sym.imm(Fl.Val.lab{Cd0.Name.quan(dead)}), Fa.Sym.list{ia, BadSym(), p_sym}},
                hw_fv, el3, e03, e13, e23,
                (%Equal.sym(List<&2, Bool>, Out.s(Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{t1}, ds})), sf, es_f) : BadList(CountTrue(_), es3); hbl3),
                ({==}, ({==}, hpb)), henv3)))

def run.term.ref_ok(t: Bk.Term, +fd: Bool, +s: Nt.Side, +k0: List<&2, Word(8n)>, +ns: Nm.Trie<Fc.Info>, +sg: Nm.Trie<Nv.Sig>,
  +e_trm: List<&2, Bk.Term>, +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +hd: Maybe<&2, Bool>,
  +ds: List<&2, Nv.Pend>, +xs: List<&2, El.Arg>,
  +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +e_sym: Fa.Sym, +p_sym: Fa.Sym, +all_sym: Fa.Sym,
  +hvars: {AllVars(e_trm) == True{} : Bool},
  hhd: HeadInv(hd, t),
  +hpb: PendBad(ds, xs, p_sym),
  hbl: BadList(CountTrue(Out.s(Nv.Term.out(sg, t, tn, Some{k}, hd, ds))), e_sym),
  hwaits: {El.Eval.waits(El.Eval.walk(t, e_trm, xs)) == False{} : Bool},
  +elen: {EnvLen(env) == 3n : Nat},
  +e0: {EnvAt(env, 0n) == e_sym : Fa.Sym},
  +e1: {EnvAt(env, 1n) == p_sym : Fa.Sym},
  +e2: {EnvAt(env, 2n) == all_sym : Fa.Sym},
  +henv: EnvRefOk(env, sg, Nt.Home.def{s, k0}, u),
  +hbs: {FlBlocksRefOk(bs, sg, Nt.Home.def{s, k0}, u) == True{} : Bool}) ->
  FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Term.out(sg, t, tn, Some{k}, hd, ds))),
    Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u):
  match t hhd hbl hwaits:
    case Bk.Term.Var{+i} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Var.out(i, List.get(&2, Bool, tn, i))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Var.out(i, List.get(&2, Bool, tn, i)), sg, None{}, var.out.ref_ok(i, List.get(&2, Bool, tn, i), sg)), henv, hbs)
    case Bk.Term.Ref{+j} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Ref.out(j, Nm.Trie.get(Nv.Sig, j, sg))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Ref.out(j, Nm.Trie.get(Nv.Sig, j, sg)), sg, None{}, ref.out.ref_ok(j, Nm.Trie.get(Nv.Sig, j, sg), sg, {==})), henv, hbs)
    case Bk.Term.Ann{+x, _} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Ann.out(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Ann.out(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), sg, None{},
          ann.out.ref_ok(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), sg, term.out.ref_ok(sg, x, tn, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Let{+q, +v, +f} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Let.out(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Let.out(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{})), sg, None{},
          let.out.ref_ok(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}), sg,
            term.out.ref_ok(sg, v, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, f, Con{Cd0.Quan.is_dead(q), tn}, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Min{+a, +b} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Min.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Min.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), sg, None{},
          min.out.ref_ok(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}), sg,
            term.out.ref_ok(sg, a, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, b, tn, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Lam{+p_q, +b} _ hbl0 hw0:
      +ds1 = Nv.Pend.some(ds)
      +ob = Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), ds1), tn}, Some{k}, None{}, Nv.Lam.rest(ds1))
      run.lam.step(ds, xs, p_sym, ob, p_q, b, fd, s, k0, ns, sg, k, e_trm, tn, env, n, bs, u, e_sym, all_sym,
        hpb, {==}, hbl0, hw0, elen, e0, e1, e2, henv, hbs,
        +qa => +v_idx => +drest => +xrest => +prest => +env2 => +n2 => +es2 => +t0 => _ => hw_b => el2 => e02 => e12 => e22 => hbl2 => hpb2 => henv2 =>
          run.term.ref_ok(b, fd, s, k0, ns, sg, Con{Bk.Term.Var{v_idx}, e_trm},
            Con{Nv.Lam.is_raw(Cd0.Quan.is_dead(p_q), Con{Nv.Pend.arg{t0}, drest}), tn}, k, None{}, drest, xrest,
            env2, n2, bs, u, es2, prest, all_sym, hvars, Unit{}, hpb2, hbl2, hw_b, el2, e02, e12, e22, henv2, hbs))
    case Bk.Term.App{+q, +f, +x} hhd0 hbl0 hw0:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd0.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(Some{k}), dead), x, tn)
      +etk_hd = head.takes.eq(hd, q, f, x, hhd0)
      +of = Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, Some{k}), Some{tk}, Nv.Call.args(o, ds))
      +ox = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      run.app.step(o, of, ox, q, f, x, tk, fd, s, k0, ns, sg, e_trm, tn, k, ds, xs, env, n, bs, u, e_sym, p_sym, all_sym,
        call.mode.arg_is_var(tk, Bool.or(Nv.Me.tree(Some{k}), dead), x, tn), etk_hd, {==},
        term.out.ref_ok(sg, f, tn, Nv.Call.in_tree(o, Some{k}), Some{tk}, Nv.Call.args(o, ds)),
        term.out.ref_ok(sg, x, tn, None{}, None{}, Nil{}),
        hvars, hpb, hbl0, hw0, elen, e0, e1, e2, henv, hbs,
        +t1 => +xs2 => +env3 => +n3 => +es3 => +ps3 => hw_f => el3 => e03 => e13 => e23 => hbl3 => hpb3 => henv3 =>
          run.term.ref_ok(f, fd, s, k0, ns, sg, e_trm, tn, k, Some{tk}, Con{Nv.Pend.arg{t1}, ds}, xs2,
            env3, n3, bs, u, es3, ps3, all_sym, hvars, etk_hd, hpb3, hbl3, hw_f, el3, e03, e13, e23, henv3, hbs))
    case Bk.Term.Tup{+q, +a, +b} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Tup.out(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Tup.out(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), sg, None{},
          tup.out.ref_ok(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}), sg,
            term.out.ref_ok(sg, a, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, b, tn, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Prj{+h} _ _ hw0:
      pend_bad.split(ds, xs, p_sym, hpb,
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Prj.out(Some{k}, ds, Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Prj.rest(Nv.Pend.some(ds)))))),
          Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u),
        +sp => hsp => run.prj.step(sp, h, fd, s, k0, ns, sg, e_trm, tn, k, ds, xs, p_sym, env, n, bs, u, hsp, hw0, elen, e1, henv, hbs))
    case Bk.Term.Mat{+k_m, +h, +m} _ _ hw0:
      pend_bad.split(ds, xs, p_sym, hpb,
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Mat.out(Some{k}, ds, Nv.Mat.mode(Nv.Pend.some(ds), Nv.Mat.fields(h)), k_m,
          Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Mat.hit(Nv.Mat.mode(Nv.Pend.some(ds), Nv.Mat.fields(h)), Nv.Pend.some(ds))),
          Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(Nv.Mat.mode(Nv.Pend.some(ds), Nv.Mat.fields(h)), Nv.Pend.some(ds)))))),
          Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u),
        +sp => hsp => run.mat.step(sp, k_m, h, m, fd, s, k0, ns, sg, e_trm, tn, k, ds, xs, p_sym, env, n, bs, u, hsp, hw0, elen, e1, hbs))
    case Bk.Term.Efq{} _ _ hw0:
      pend_bad.split(ds, xs, p_sym, hpb,
        FlatRefOk(Fa.Code.flat(Who.Code.with(fd, Nv.Out.code(Nv.Fun.out(ds, Some{k}, False{}, Nil{}, Cd0.Code.stuck{}))),
          Fa.Place{Nt.Home.def{s, k0}, ns}, env, n, bs, u), sg, Nt.Home.def{s, k0}, u),
        +sp => hsp => run.efq.step(sp, fd, s, k0, ns, sg, e_trm, k, ds, xs, p_sym, env, n, bs, u, hsp, hw0, hbs))
    case Bk.Term.Lab{+j} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.lab{j}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.lab{j}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Rfl{} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.rfl{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.rfl{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Rwt{+e, _, +f} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Rwt.out(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}))), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Rwt.out(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})), sg, None{},
          rwt.out.ref_ok(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), sg,
            term.out.ref_ok(sg, e, tn, None{}, None{}, Nil{}), term.out.ref_ok(sg, f, tn, None{}, None{}, Nil{}))), henv, hbs)
    case Bk.Term.Typ{_} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.All{_, _, _} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Sig{_, _, _} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Enu{_} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)
    case Bk.Term.Eql{_, _, _} _ _ _:
      leaf.flat.ref_ok.of(fd, s, k0, ns, sg, Nv.Out.leaf(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}})), env, n, bs, u,
        out.leaf.ref_ok(ds, Some{k}, Nv.Out.value(Nil{}, Cd0.Code.ret{Cd0.Atom.opq{}}), sg, None{}, ({==}, ({==}, ({==}, {==})))), henv, hbs)

def term.is_fun.false.waits(v: Bk.Term, h: {Nv.Term.is_fun(v) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk(v, Nil{}, Nil{})) == False{} : Bool}:
  match v h:
    case Bk.Term.App{_, _, Bk.Term.Var{_}} h0:
      h0
    case Bk.Term.App{_, _, Bk.Term.Ref{_}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Ann{_, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Let{_, _, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Min{_, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Lam{_, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.App{_, _, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Tup{_, _, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Prj{_}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Mat{_, _, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Efq{}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Lab{_}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Rfl{}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Rwt{_, _, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Typ{_}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.All{_, _, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Sig{_, _, _}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Enu{_}} _:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Eql{_, _, _}} _:
      {==}
    case Bk.Term.Lam{_, _} hf:
      K.ft({True{} == False{} : Bool}, hf)
    case Bk.Term.Prj{_} hf:
      K.ft({True{} == False{} : Bool}, hf)
    case Bk.Term.Mat{_, _, _} hf:
      K.ft({True{} == False{} : Bool}, hf)
    case Bk.Term.Efq{} hf:
      K.ft({True{} == False{} : Bool}, hf)
    case Bk.Term.Var{_} _:
      {==}
    case Bk.Term.Ref{_} _:
      {==}
    case Bk.Term.Ann{_, _} _:
      {==}
    case Bk.Term.Let{_, _, _} _:
      {==}
    case Bk.Term.Min{_, _} _:
      {==}
    case Bk.Term.Tup{_, _, _} _:
      {==}
    case Bk.Term.Lab{_} _:
      {==}
    case Bk.Term.Rfl{} _:
      {==}
    case Bk.Term.Rwt{_, _, _} _:
      {==}
    case Bk.Term.Typ{_} _:
      {==}
    case Bk.Term.All{_, _, _} _:
      {==}
    case Bk.Term.Sig{_, _, _} _:
      {==}
    case Bk.Term.Enu{_} _:
      {==}
    case Bk.Term.Eql{_, _, _} _:
      {==}


def blocks.rev.len(bs: List<&2, Fl.Block>, +acc: List<&2, Fl.Block>) ->
  {List.length(&2, Fl.Block, Fa.Blocks.rev(bs, acc)) == Nat.add(List.length(&2, Fl.Block, bs), List.length(&2, Fl.Block, acc)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(Nat,
        List.length(&2, Fl.Block, Fa.Blocks.rev(rest, Con{b, acc})),
        Nat.add(List.length(&2, Fl.Block, rest), 1n+List.length(&2, Fl.Block, acc)),
        1n+Nat.add(List.length(&2, Fl.Block, rest), List.length(&2, Fl.Block, acc)),
        blocks.rev.len(rest, Con{b, acc}),
        K.add.succ(List.length(&2, Fl.Block, rest), List.length(&2, Fl.Block, acc)))

def blocks.app.len(xs: List<&2, Fl.Block>, +ys: List<&2, Fl.Block>) ->
  {List.length(&2, Fl.Block, List.append(&2, Fl.Block, xs, ys)) == Nat.add(List.length(&2, Fl.Block, xs), List.length(&2, Fl.Block, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, Fl.Block, List.append(&2, Fl.Block, rest, ys)),
        Nat.add(List.length(&2, Fl.Block, rest), List.length(&2, Fl.Block, ys)),
        blocks.app.len(rest, ys))

def flat.blocks.ref_ok(r: Fa.Flat, +f0: Nt.Fn, +n0: Nat, +then: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u0: Nat,
  hr: FlatRefOk(r, sg, own_h, u0),
  hu: {Flat.u(r) == Nat.add(1n+List.length(&2, Fl.Block, then), List.length(&2, Fl.Block, Flat.bs(r))) : Nat},
  hthen: @+u1: Nat -> Le(u0, u1) -> {FlBlocksRefOk(then, sg, own_h, u1) == True{} : Bool}) ->
  {FlBlocksRefOk(Fa.Flat.blocks(r, f0, n0, then), sg, own_h, List.length(&2, Fl.Block, Fa.Flat.blocks(r, f0, n0, then))) == True{} : Bool}:
  match r hr hu:
    case Fa.Flat{+c, +bs1, +u1} Tuple{hle, Tuple{hc, hbs1}} hu0:
      +elen : {u1 == List.length(&2, Fl.Block, Fa.Flat.blocks(Fa.Flat{c, bs1, u1}, f0, n0, then)) : Nat} =
        Equal.trans(Nat, u1, 1n+Nat.add(List.length(&2, Fl.Block, then), List.length(&2, Fl.Block, bs1)),
          1n+List.length(&2, Fl.Block, List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs1, Nil{}))), hu0,
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(List.length(&2, Fl.Block, then), List.length(&2, Fl.Block, bs1)),
            List.length(&2, Fl.Block, List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs1, Nil{}))),
            Equal.sym(Nat, List.length(&2, Fl.Block, List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs1, Nil{}))),
              Nat.add(List.length(&2, Fl.Block, then), List.length(&2, Fl.Block, bs1)),
              Equal.trans(Nat, List.length(&2, Fl.Block, List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs1, Nil{}))),
                Nat.add(List.length(&2, Fl.Block, then), List.length(&2, Fl.Block, Fa.Blocks.rev(bs1, Nil{}))),
                Nat.add(List.length(&2, Fl.Block, then), List.length(&2, Fl.Block, bs1)),
                blocks.app.len(then, Fa.Blocks.rev(bs1, Nil{})),
                Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, Fl.Block, then), z),
                  List.length(&2, Fl.Block, Fa.Blocks.rev(bs1, Nil{})), List.length(&2, Fl.Block, bs1),
                  Equal.trans(Nat, List.length(&2, Fl.Block, Fa.Blocks.rev(bs1, Nil{})), Nat.add(List.length(&2, Fl.Block, bs1), 0n), List.length(&2, Fl.Block, bs1),
                    blocks.rev.len(bs1, Nil{}), K.add.zero(List.length(&2, Fl.Block, bs1))))))))
      %elen : {FlBlocksRefOk(Con{Fl.Block{f0, Fl.Way.run{}, n0, c}, List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs1, Nil{}))}, sg, own_h, _) == True{} : Bool}
      K.and.i(FlCodeRefOk(c, sg, own_h, u1), FlBlocksRefOk(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs1, Nil{})), sg, own_h, u1), hc,
        fl.blocks.ref_ok.app(then, Fa.Blocks.rev(bs1, Nil{}), sg, own_h, u1, hthen(u1, hle),
          fl.blocks.ref_ok.rev(bs1, Nil{}, sg, own_h, u1, hbs1, {==})))

def atoms.levels.ref_ok(n: Nat, +i: Nat, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat) ->
  {FlAtomsRefOk(Fa.Atoms.levels(n, i), sg, own_h, u) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      atoms.levels.ref_ok(p, 1n+i, sg, own_h, u)

def args.zip.ref_ok(ds: List<&2, Bool>, xs: List<&2, Fl.Atom>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  hxs: {FlAtomsRefOk(xs, sg, own_h, u) == True{} : Bool}) ->
  {FlAtomsRefOk(Fa.Args.zip(ds, xs), sg, own_h, u) == True{} : Bool}:
  match ds xs hxs:
    case Nil{} _ _:
      {==}
    case Con{_, _} Nil{} _:
      {==}
    case Con{_, +drest} Con{+x, +xrest} +h0:
      K.and.i(FlAtomRefOk(x, sg, own_h, u), FlAtomsRefOk(Fa.Args.zip(drest, xrest), sg, own_h, u),
        K.and.l(FlAtomRefOk(x, sg, own_h, u), FlAtomsRefOk(xrest, sg, own_h, u), h0),
        args.zip.ref_ok(drest, xrest, sg, own_h, u, K.and.r(FlAtomRefOk(x, sg, own_h, u), FlAtomsRefOk(xrest, sg, own_h, u), h0)))

def args.code.ref_ok(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n: Nat,
  +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  hfun: {Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool},
  hxs: {FlAtomsRefOk(xs, sg, own_h, u) == True{} : Bool}) ->
  {FlCodeRefOk(Fa.Args.code(k, ds, xs, n), sg, own_h, u) == True{} : Bool}:
  +htree : {FnRefOk(Nt.Fn.tree(k), sg, own_h, u) == True{} : Bool} =
    Boo.or.r(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, own_h), Nat.is_lt(0n, u)),
      Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), hfun)
  atoms.list.ref_ok(Fa.Args.zip(ds, xs), n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, sg, own_h, u,
    args.zip.ref_ok(ds, xs, sg, own_h, u, hxs),
    +p => +m => hp => K.and.i(FnRefOk(Nt.Fn.tree(k), sg, own_h, u), FlAtomRefOk(p, sg, own_h, u) && True{},
      htree, K.and.i(FlAtomRefOk(p, sg, own_h, u), True{}, hp, {==})))

def fl.atoms.app.ref_ok(xs: List<&2, Fl.Atom>, +ys: List<&2, Fl.Atom>, +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  hxs: {FlAtomsRefOk(xs, sg, own_h, u) == True{} : Bool}, hys: {FlAtomsRefOk(ys, sg, own_h, u) == True{} : Bool}) ->
  {FlAtomsRefOk(List.append(&2, Fl.Atom, xs, ys), sg, own_h, u) == True{} : Bool}:
  match xs hxs:
    case Nil{} _:
      hys
    case Con{+a, +rest} +h0:
      K.and.i(FlAtomRefOk(a, sg, own_h, u), FlAtomsRefOk(List.append(&2, Fl.Atom, rest, ys), sg, own_h, u),
        K.and.l(FlAtomRefOk(a, sg, own_h, u), FlAtomsRefOk(rest, sg, own_h, u), h0),
        fl.atoms.app.ref_ok(rest, ys, sg, own_h, u, K.and.r(FlAtomRefOk(a, sg, own_h, u), FlAtomsRefOk(rest, sg, own_h, u), h0), hys))

def vals.blocks.ref_ok(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>,
  +sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +u: Nat,
  +hfun: {Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool}) ->
  {FlBlocksRefOk(Fa.Vals.blocks(ds, k, i, all), sg, own_h, u) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      +hcall : {FnRefOk(Nt.Fn.call(k), sg, own_h, u) == True{} : Bool} =
        Boo.or.r(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k}, own_h), Nat.is_lt(0n, u)),
          Maybe.is_some(&2, Nv.Sig, Nm.Trie.get(Nv.Sig, k, sg)), sig.fun.is_some(Nm.Trie.get(Nv.Sig, k, sg), hfun))
      K.and.i(FnRefOk(Nt.Fn.call(k), sg, own_h, u) && FlAtomsRefOk(Fa.Vals.atoms(i), sg, own_h, u), True{},
        K.and.i(FnRefOk(Nt.Fn.call(k), sg, own_h, u), FlAtomsRefOk(Fa.Vals.atoms(i), sg, own_h, u),
          hcall, fl.atoms.app.ref_ok(Fa.Atoms.levels(i, 1n), [Fl.Atom.loc{0n}], sg, own_h, u, atoms.levels.ref_ok(i, 1n, sg, own_h, u), {==})), {==})
    case Con{_, Con{+d2, +rest}}:
      K.and.i(FlCodeRefOk(Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i), sg, own_h, u),
        FlBlocksRefOk(Fa.Vals.blocks(Con{d2, rest}, k, 1n+i, all), sg, own_h, u),
        args.code.ref_ok(k, all, Fa.Vals.atoms(i), 1n+i, sg, own_h, u, hfun,
          fl.atoms.app.ref_ok(Fa.Atoms.levels(i, 1n), [Fl.Atom.loc{0n}], sg, own_h, u, atoms.levels.ref_ok(i, 1n, sg, own_h, u), {==})),
        vals.blocks.ref_ok(Con{d2, rest}, k, 1n+i, all, sg, own_h, u, hfun))

def sig.of.true.is_fun(ar: Maybe<&2, Nat>) -> {Pl.Sig.is_fun(Some{Nv.Sig.of(True{}, ar)}) == True{} : Bool}:
  match ar:
    case None{}:
      {==}
    case Some{0n}:
      {==}
    case Some{1n+_}:
      {==}

def def.code.true.name(ar: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  {Cd0.Def.name(Nv.Def.code.of(Nv.Sig.of(True{}, ar), sg, k, v)) == k : List<&2, Word(8n)>}:
  match ar:
    case None{}:
      {==}
    case Some{0n}:
      {==}
    case Some{1n+_}:
      {==}

def out.ref_ok.code(o: Nv.Out, +sg: Nm.Trie<Nv.Sig>, +me: Maybe<&2, List<&2, Word(8n)>>, ho: OutRefOk(o, sg, me)) ->
  {Cd0RefOk(Nv.Out.code(o), sg, me) == True{} : Bool}:
  match o ho:
    case Nv.Out{_, _, _, _, _} Tuple{hc0, _}:
      hc0

def def.with.fun.raw(fd: Bool, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.fun{k, dead, c}) == Cd0.Def.fun{k, dead, Who.Code.with(fd, c)} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def def.with.run.raw(fd: Bool, +k: List<&2, Word(8n)>, +c: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.run{k, c}) == Cd0.Def.run{k, Who.Code.with(fd, c)} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def def.blocks.ref_ok.go(takes: Bool, +ar: Maybe<&2, Nat>, +fd: Bool, s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>,
  +k: List<&2, Word(8n)>, +v: Bk.Term,
  et: {Nv.Term.is_fun(v) == takes : Bool},
  ear: {Nv.Term.arity(v) == ar : Maybe<&2, Nat>},
  eg: {Nm.Trie.get(Nv.Sig, k, sg) == Some{Nv.Sig.of(takes, ar)} : Maybe<&2, Nv.Sig>}) ->
  {FlBlocksRefOk(Pl.Side.blocks(s, ns, Fc.Def.args(takes, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, ar), sg, k, v))),
    sg, Nt.Home.def{s, k},
    List.length(&2, Fl.Block, Pl.Side.blocks(s, ns, Fc.Def.args(takes, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, ar), sg, k, v))))) == True{} : Bool}:
  match takes ar s et eg:
    case True{} +ar0 Nt.Side.call{} _ eg0:
      +hfun : {Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool} =
        (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Some{Nv.Sig.of(True{}, ar0)}, eg0) : {Pl.Sig.is_fun(_) == True{} : Bool};
         sig.of.true.is_fun(ar0))
      +ds = Fc.Def.args(True{}, v)
      +n = List.length(&2, Bool, ds)
      +c_cut = Gh.dcode(sg, k, v)
      +ed : {Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v)) == Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Who.Code.with(fd, c_cut)} : Cd0.Def} =
        Equal.trans(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v)),
          Who.Def.with(fd, Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), c_cut}),
          Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Who.Code.with(fd, c_cut)},
          Equal.cong(Cd0.Def, Cd0.Def, z => Who.Def.with(fd, z), Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v), Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), c_cut}, Sg.of.fun(ar0, sg, k, v)),
          def.with.fun.raw(fd, k, Nv.Term.is_dead_fun(v), c_cut))
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v)), Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Who.Code.with(fd, c_cut)}, ed) :
        {FlBlocksRefOk(Pl.Side.blocks(Nt.Side.call{}, ns, ds, _), sg, Nt.Home.def{Nt.Side.call{}, k}, List.length(&2, Fl.Block, Pl.Side.blocks(Nt.Side.call{}, ns, ds, _))) == True{} : Bool}
      K.and.i(FlCodeRefOk(Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n), sg, Nt.Home.def{Nt.Side.call{}, k}, 1n), True{},
        args.code.ref_ok(k, ds, Fa.Atoms.levels(n, 0n), n, sg, Nt.Home.def{Nt.Side.call{}, k}, 1n, hfun, atoms.levels.ref_ok(n, 0n, sg, Nt.Home.def{Nt.Side.call{}, k}, 1n)), {==})
    case False{} _ Nt.Side.call{} et0 _:
      +c_out = Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}))
      +c_cut : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], c_out}
      +env0 = Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}])
      +env3 = env.cut3(Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}, env0)
      +r = Fa.Code.flat(Who.Code.with(fd, c_cut), Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, env0, 0n, Nil{}, 1n)
      +ez : {CountTrue(Out.s(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}))) == 0n : Nat} =
        mask.bound.zero(Out.s(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})), term.out.bound(sg, v, Nil{}, Some{k}, None{}, Nil{}))
      +hbl0 : BadList(CountTrue(Out.s(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}))), Fa.Sym.imm(Fl.Val.nil{})) =
        (%Equal.sym(Nat, CountTrue(Out.s(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}))), 0n, ez) : BadList(_, Fa.Sym.imm(Fl.Val.nil{})); Unit{})
      +hr : FlatRefOk(r, sg, Nt.Home.def{Nt.Side.call{}, k}, 1n) =
        (%Equal.sym(Cd0.Code, Who.Code.with(fd, c_cut), Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c_out)},
          code.with.cut(fd, [Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], c_out)) :
          FlatRefOk(Fa.Code.flat(_, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, env0, 0n, Nil{}, 1n), sg, Nt.Home.def{Nt.Side.call{}, k}, 1n);
         run.term.ref_ok(v, fd, Nt.Side.call{}, k, ns, sg, Nil{}, Nil{}, k, None{}, Nil{}, Nil{},
           env3, 0n, Nil{}, 1n, Fa.Sym.imm(Fl.Val.nil{}), Fa.Sym.imm(Fl.Val.nil{}), Fa.Sym.imm(Fl.Val.nil{}),
           {==}, Unit{}, Unit{}, hbl0, term.is_fun.false.waits(v, et0), {==}, {==}, {==}, {==},
           env.cut3.ok(Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}, env0, sg, Nt.Home.def{Nt.Side.call{}, k}, 1n, {==}, {==}, {==}), {==}))
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Cd0.Def.run{k, c_cut}), Cd0.Def.run{k, Who.Code.with(fd, c_cut)}, def.with.run.raw(fd, k, c_cut)) :
        {FlBlocksRefOk(Pl.Side.blocks(Nt.Side.call{}, ns, Nil{}, _), sg, Nt.Home.def{Nt.Side.call{}, k}, List.length(&2, Fl.Block, Pl.Side.blocks(Nt.Side.call{}, ns, Nil{}, _))) == True{} : Bool}
      flat.blocks.ref_ok(r, Nt.Fn.call(k), 0n, Nil{}, sg, Nt.Home.def{Nt.Side.call{}, k}, 1n, hr,
        code.flat.u_eq(Who.Code.with(fd, c_cut), Nt.Home.def{Nt.Side.call{}, k}, ns, env0, 0n, 1n),
        +u1 => _ => {==})
    case True{} +ar0 Nt.Side.value{} _ eg0:
      +hfun : {Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool} =
        (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Some{Nv.Sig.of(True{}, ar0)}, eg0) : {Pl.Sig.is_fun(_) == True{} : Bool};
         sig.of.true.is_fun(ar0))
      +ds = Fc.Def.args(True{}, v)
      +d_cd = Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v))
      +ek : {Cd0.Def.name(d_cd) == k : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>, Cd0.Def.name(d_cd), Cd0.Def.name(Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v)), k,
          Who.name.with(fd, Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v)),
          def.code.true.name(ar0, sg, k, v))
      %Equal.sym(List<&2, Word(8n)>, Cd0.Def.name(d_cd), k, ek) :
        {FlBlocksRefOk(Fa.Vals.blocks(ds, _, 0n, ds), sg, Nt.Home.def{Nt.Side.value{}, k}, List.length(&2, Fl.Block, Fa.Vals.blocks(ds, _, 0n, ds))) == True{} : Bool}
      vals.blocks.ref_ok(ds, k, 0n, ds, sg, Nt.Home.def{Nt.Side.value{}, k}, List.length(&2, Fl.Block, Fa.Vals.blocks(ds, k, 0n, ds)), hfun)
    case False{} _ Nt.Side.value{} _ _:
      {==}
    case True{} +ar0 Nt.Side.tree{} _ eg0:
      +hfun : {Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)) == True{} : Bool} =
        (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Some{Nv.Sig.of(True{}, ar0)}, eg0) : {Pl.Sig.is_fun(_) == True{} : Bool};
         sig.of.true.is_fun(ar0))
      +c_out = Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]))
      +c_cut : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], c_out}
      +ed : {Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v)) == Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Who.Code.with(fd, c_cut)} : Cd0.Def} =
        Equal.trans(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v)),
          Who.Def.with(fd, Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), c_cut}),
          Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Who.Code.with(fd, c_cut)},
          Equal.cong(Cd0.Def, Cd0.Def, z => Who.Def.with(fd, z), Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v), Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), c_cut}, Sg.of.fun(ar0, sg, k, v)),
          def.with.fun.raw(fd, k, Nv.Term.is_dead_fun(v), c_cut))
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(True{}, ar0), sg, k, v)), Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Who.Code.with(fd, c_cut)}, ed) :
        {FlBlocksRefOk(Pl.Side.blocks(Nt.Side.tree{}, ns, Fc.Def.args(True{}, v), _), sg, Nt.Home.def{Nt.Side.tree{}, k}, List.length(&2, Fl.Block, Pl.Side.blocks(Nt.Side.tree{}, ns, Fc.Def.args(True{}, v), _))) == True{} : Bool}
      +r = Fa.Code.flat(Who.Code.with(fd, c_cut), Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n)
      +ho = term.out.ref_ok(sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}])
      +hc_out : {Cd0RefOk(c_out, sg, Some{k}) == True{} : Bool} =
        out.ref_ok.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]), sg, Some{k}, ho)
      +hr : FlatRefOk(r, sg, Nt.Home.def{Nt.Side.tree{}, k}, 4n) =
        code.flat.ref_ok(Who.Code.with(fd, c_cut), Nt.Side.tree{}, k, ns, sg, Some{k}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n,
          cd0.ref_ok.with(fd, c_cut, sg, Some{k}, hc_out), ({==}, {==}), env.with.ref_ok([Fl.Atom.loc{0n}], Lv.Levels.none(Fa.Sym), sg, Nt.Home.def{Nt.Side.tree{}, k}, 4n, {==}, {==}), {==})
      +then_bs : List<&2, Fl.Block> = [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}]
      flat.blocks.ref_ok(r, Nt.Fn.tree(k), 1n, then_bs, sg, Nt.Home.def{Nt.Side.tree{}, k}, 4n, hr,
        code.flat.u_eq(Who.Code.with(fd, c_cut), Nt.Home.def{Nt.Side.tree{}, k}, ns, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, 4n),
        +u1 => +hle4 =>
          +h3 : {FnRefOk(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, sg, Nt.Home.def{Nt.Side.tree{}, k}, u1) == True{} : Bool} =
            Boo.or.l(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, Nt.Home.def{Nt.Side.tree{}, k}), Nat.is_lt(3n, u1)),
              Bool.and(False{}, Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))),
              K.and.i(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, Nt.Home.def{Nt.Side.tree{}, k}), Nat.is_lt(3n, u1),
                home.refl(Nt.Home.def{Nt.Side.tree{}, k}), K.lt.le.lt(3n, 4n, u1, {==}, hle4)))
          +htree : {FnRefOk(Nt.Fn.tree(k), sg, Nt.Home.def{Nt.Side.tree{}, k}, u1) == True{} : Bool} =
            Boo.or.r(Bool.and(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, Nt.Home.def{Nt.Side.tree{}, k}), Nat.is_lt(0n, u1)),
              Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), hfun)
          +hpap_ok : {FlCodeRefOk(Fl.Code.push{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Nil{},
            Fa.Atoms.list([Fl.Atom.imm{Fl.Val.lab{Cd0.Name.quan(False{})}}, Fl.Atom.loc{0n}], 2n, p => n => Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, p]})},
            sg, Nt.Home.def{Nt.Side.tree{}, k}, u1) == True{} : Bool} =
            K.and.i(FnRefOk(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, sg, Nt.Home.def{Nt.Side.tree{}, k}, u1) && True{}, True{},
              K.and.i(FnRefOk(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, sg, Nt.Home.def{Nt.Side.tree{}, k}, u1), True{}, h3, {==}), {==})
          +hpap_ok2 : {FlCodeRefOk(Fl.Code.push{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Nil{},
            Fa.Atoms.list([Fl.Atom.imm{Fl.Val.lab{Cd0.Name.quan(True{})}}, Fl.Atom.loc{0n}], 2n, p => n => Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, p]})},
            sg, Nt.Home.def{Nt.Side.tree{}, k}, u1) == True{} : Bool} =
            K.and.i(FnRefOk(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, sg, Nt.Home.def{Nt.Side.tree{}, k}, u1) && True{}, True{},
              K.and.i(FnRefOk(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, sg, Nt.Home.def{Nt.Side.tree{}, k}, u1), True{}, h3, {==}), {==})
          +hframe : {FlCodeRefOk(Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, sg, Nt.Home.def{Nt.Side.tree{}, k}, u1) == True{} : Bool} =
            K.and.i(FnRefOk(Nt.Fn.tree(k), sg, Nt.Home.def{Nt.Side.tree{}, k}, u1), True{}, htree, {==})
          K.and.i(FlCodeRefOk(Fl.Code.push{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Nil{}, Fa.Atoms.list([Fl.Atom.imm{Fl.Val.lab{Cd0.Name.quan(False{})}}, Fl.Atom.loc{0n}], 2n, p => n => Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, p]})}, sg, Nt.Home.def{Nt.Side.tree{}, k}, u1),
            FlBlocksRefOk([Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}], sg, Nt.Home.def{Nt.Side.tree{}, k}, u1),
            hpap_ok,
            K.and.i(FlCodeRefOk(Fl.Code.push{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Nil{}, Fa.Atoms.list([Fl.Atom.imm{Fl.Val.lab{Cd0.Name.quan(True{})}}, Fl.Atom.loc{0n}], 2n, p => n => Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, p]})}, sg, Nt.Home.def{Nt.Side.tree{}, k}, u1),
              FlBlocksRefOk([Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}], sg, Nt.Home.def{Nt.Side.tree{}, k}, u1),
              hpap_ok2,
              K.and.i(FlCodeRefOk(Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, sg, Nt.Home.def{Nt.Side.tree{}, k}, u1), True{}, hframe, {==}))))
    case False{} _ Nt.Side.tree{} _ _:
      +c_out = Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}))
      +c_cut : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], c_out}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Cd0.Def.run{k, c_cut}), Cd0.Def.run{k, Who.Code.with(fd, c_cut)}, def.with.run.raw(fd, k, c_cut)) :
        {FlBlocksRefOk(Pl.Side.blocks(Nt.Side.tree{}, ns, Nil{}, _), sg, Nt.Home.def{Nt.Side.tree{}, k}, List.length(&2, Fl.Block, Pl.Side.blocks(Nt.Side.tree{}, ns, Nil{}, _))) == True{} : Bool}
      {==}

def def.blocks.ref_ok(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term,
  eg: {Nm.Trie.get(Nv.Sig, k, sg) == Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>}) ->
  {FlBlocksRefOk(Who.Blocks(fd, s, sg, ns, Cf.core(k, v)), sg, Nt.Home.def{s, k}, List.length(&2, Fl.Block, Who.Blocks(fd, s, sg, ns, Cf.core(k, v)))) == True{} : Bool}:
  def.blocks.ref_ok.go(Nv.Term.is_fun(v), Nv.Term.arity(v), fd, s, sg, ns, k, v, {==}, {==}, eg)



# Bridge: FlCodeRefOk + Homes.within -> Sr.FlCodeOk (zero templates!)
# -------------------------------------------------------------------

def FnWithin(f: Nt.Fn, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Data:
  {Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))) == True{} : Bool}

def FnGood(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, f: Nt.Fn) -> Data:
  K.P2({FnRefOk(f, sg, own_h, bound) == True{} : Bool}, FnWithin(f, t, ps))

def fn.good.rt(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  n: Nat, +hle: Le(n, 129n)) -> Sr.RtOk(f => FnGood(sg, own_h, bound, t, ps, f), n):
  match n hle:
    case 0n _: Unit{}
    case 1n+(+p) +h0:
      ((K.le.lt(p, 129n, h0), {==}),
       fn.good.rt(sg, own_h, bound, t, ps, p, K.le.trans(p, 1n+p, 129n, K.le.succ(p, p, K.le.refl(p)), h0)))

def fl.val.fun.ok(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  vs: Fl.Val, +f: Nt.Fn, hf: FnGood(sg, own_h, bound, t, ps, f)) -> Sr.FlValOk(g => FnGood(sg, own_h, bound, t, ps, g), Fl.Val.fun{f, vs}):
  Fv.val.at.f(11n, Data, vs, u => Sr.FlValOk(g => FnGood(sg, own_h, bound, t, ps, g), Fl.Val.fun{f, u}), _ => Unit, _ => T => T, _ => Unit{}, {==}, (hf, Unit{}))

def fl.val.exp.ok(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  vs: Fl.Val, +f: Nt.Fn, hf: FnGood(sg, own_h, bound, t, ps, f)) -> Sr.FlValOk(g => FnGood(sg, own_h, bound, t, ps, g), Fl.Val.exp{f, vs}):
  Fv.val.at.f(11n, Data, vs, u => Sr.FlValOk(g => FnGood(sg, own_h, bound, t, ps, g), Fl.Val.exp{f, u}), _ => Unit, _ => T => T, _ => Unit{}, {==}, (hf, Unit{}))

def fl.val.to.ok(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  v: Fl.Val, +r: List<&2, Nt.Home>,
  +href: {FlValRefOk(v, sg, own_h, bound) == True{} : Bool},
  +hwin: {Bp.Homes.within(Bp.Val.homes(v, r), t, ps) == True{} : Bool},
  -P: Type,
  cont: Sr.FlValOk(g => FnGood(sg, own_h, bound, t, ps, g), v) -> {Bp.Homes.within(r, t, ps) == True{} : Bool} -> P) -> P:
  match v href hwin:
    case Fl.Val.fun{+f, +vs} +hr0 +hw0:
      +hf_in : FnGood(sg, own_h, bound, t, ps, f) = (K.and.l(FnRefOk(f, sg, own_h, bound), FlValRefOk(vs, sg, own_h, bound), hr0),
        K.and.l(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Val.homes(vs, r), t, ps), hw0))
      fl.val.to.ok(sg, own_h, bound, t, ps, vs, r,
        K.and.r(FnRefOk(f, sg, own_h, bound), FlValRefOk(vs, sg, own_h, bound), hr0),
        K.and.r(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Val.homes(vs, r), t, ps), hw0),
        P, _ => hwr => cont(fl.val.fun.ok(sg, own_h, bound, t, ps, vs, f, hf_in), hwr))
    case Fl.Val.exp{+f, +vs} +hr0 +hw0:
      +hf_in : FnGood(sg, own_h, bound, t, ps, f) = (K.and.l(FnRefOk(f, sg, own_h, bound), FlValRefOk(vs, sg, own_h, bound), hr0),
        K.and.l(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Val.homes(vs, r), t, ps), hw0))
      fl.val.to.ok(sg, own_h, bound, t, ps, vs, r,
        K.and.r(FnRefOk(f, sg, own_h, bound), FlValRefOk(vs, sg, own_h, bound), hr0),
        K.and.r(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Val.homes(vs, r), t, ps), hw0),
        P, _ => hwr => cont(fl.val.exp.ok(sg, own_h, bound, t, ps, vs, f, hf_in), hwr))
    case Fl.Val.tup{_, +a, +b0} +hr0 hw0:
      fl.val.to.ok(sg, own_h, bound, t, ps, a, Bp.Val.homes(b0, r),
        K.and.l(FlValRefOk(a, sg, own_h, bound), FlValRefOk(b0, sg, own_h, bound), hr0), hw0,
        P, _ => hwb => fl.val.to.ok(sg, own_h, bound, t, ps, b0, r,
          K.and.r(FlValRefOk(a, sg, own_h, bound), FlValRefOk(b0, sg, own_h, bound), hr0), hwb, P, _ => hwr => cont(Unit{}, hwr)))
    case Fl.Val.ctor{_, +vs} hr0 hw0:
      fl.val.to.ok(sg, own_h, bound, t, ps, vs, r, hr0, hw0, P, _ => hwr => cont(Unit{}, hwr))
    case Fl.Val.con{+a, +b0} +hr0 hw0:
      fl.val.to.ok(sg, own_h, bound, t, ps, a, Bp.Val.homes(b0, r),
        K.and.l(FlValRefOk(a, sg, own_h, bound), FlValRefOk(b0, sg, own_h, bound), hr0), hw0,
        P, _ => hwb => fl.val.to.ok(sg, own_h, bound, t, ps, b0, r,
          K.and.r(FlValRefOk(a, sg, own_h, bound), FlValRefOk(b0, sg, own_h, bound), hr0), hwb, P, _ => hwr => cont(Unit{}, hwr)))
    case Fl.Val.lab{_} _ hw0: cont(Unit{}, hw0)
    case Fl.Val.rfl{} _ hw0: cont(Unit{}, hw0)
    case Fl.Val.opq{} _ hw0: cont(Unit{}, hw0)
    case Fl.Val.nil{} _ hw0: cont(Unit{}, hw0)
    case Fl.Val.odd{_} _ hw0: cont(Unit{}, hw0)
    case Fl.Val.nat{_} _ hw0: cont(Unit{}, hw0)
    case Fl.Val.u32{_} _ hw0: cont(Unit{}, hw0)
    case Fl.Val.word{_, _} _ hw0: cont(Unit{}, hw0)

def fl.atom.to.ok(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  a: Fl.Atom, +r: List<&2, Nt.Home>,
  +href: {FlAtomRefOk(a, sg, own_h, bound) == True{} : Bool},
  +hwin: {Bp.Homes.within(Bp.Atom.homes(a, r), t, ps) == True{} : Bool},
  -P: Type,
  cont: Sr.FlAtomOk(g => FnGood(sg, own_h, bound, t, ps, g), a) -> {Bp.Homes.within(r, t, ps) == True{} : Bool} -> P) -> P:
  match a href hwin:
    case Fl.Atom.loc{_} _ hw0: cont(Unit{}, hw0)
    case Fl.Atom.imm{+v} hr0 hw0: fl.val.to.ok(sg, own_h, bound, t, ps, v, r, hr0, hw0, P, cont)

def fl.atoms.to.ok(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  as: List<&2, Fl.Atom>, +r: List<&2, Nt.Home>,
  +href: {FlAtomsRefOk(as, sg, own_h, bound) == True{} : Bool},
  +hwin: {Bp.Homes.within(Bp.Atoms.homes(as, r), t, ps) == True{} : Bool},
  -P: Type,
  cont: Sr.FlAtomsOk(g => FnGood(sg, own_h, bound, t, ps, g), as) -> {Bp.Homes.within(r, t, ps) == True{} : Bool} -> P) -> P:
  match as href hwin:
    case Nil{} _ hw0: cont(Unit{}, hw0)
    case Con{+a, +rest} +hr0 hw0:
      fl.atom.to.ok(sg, own_h, bound, t, ps, a, Bp.Atoms.homes(rest, r),
        K.and.l(FlAtomRefOk(a, sg, own_h, bound), FlAtomsRefOk(rest, sg, own_h, bound), hr0), hw0,
        P, ha => hw1 => fl.atoms.to.ok(sg, own_h, bound, t, ps, rest, r,
          K.and.r(FlAtomRefOk(a, sg, own_h, bound), FlAtomsRefOk(rest, sg, own_h, bound), hr0), hw1,
          P, hrest => hwr => cont((ha, hrest), hwr)))

def fl.op.to.ok(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  o: Fl.Op, +r: List<&2, Nt.Home>,
  +href: {FlOpRefOk(o, sg, own_h, bound) == True{} : Bool},
  +hwin: {Bp.Homes.within(Bp.Op.homes(o, r), t, ps) == True{} : Bool},
  -P: Type,
  cont: Sr.FlOpOk(g => FnGood(sg, own_h, bound, t, ps, g), o) -> {Bp.Homes.within(r, t, ps) == True{} : Bool} -> P) -> P:
  match o href hwin:
    case Fl.Op.tup{_, +a, +b0} +hr0 hw0:
      fl.atom.to.ok(sg, own_h, bound, t, ps, a, Bp.Atom.homes(b0, r),
        K.and.l(FlAtomRefOk(a, sg, own_h, bound), FlAtomRefOk(b0, sg, own_h, bound), hr0), hw0,
        P, ha => hw1 => fl.atom.to.ok(sg, own_h, bound, t, ps, b0, r,
          K.and.r(FlAtomRefOk(a, sg, own_h, bound), FlAtomRefOk(b0, sg, own_h, bound), hr0), hw1, P, hb => hwr => cont((ha, hb), hwr)))
    case Fl.Op.con{+a, +b0} +hr0 hw0:
      fl.atom.to.ok(sg, own_h, bound, t, ps, a, Bp.Atom.homes(b0, r),
        K.and.l(FlAtomRefOk(a, sg, own_h, bound), FlAtomRefOk(b0, sg, own_h, bound), hr0), hw0,
        P, ha => hw1 => fl.atom.to.ok(sg, own_h, bound, t, ps, b0, r,
          K.and.r(FlAtomRefOk(a, sg, own_h, bound), FlAtomRefOk(b0, sg, own_h, bound), hr0), hw1, P, hb => hwr => cont((ha, hb), hwr)))
    case Fl.Op.ctor{_, +as} hr0 hw0:
      fl.atoms.to.ok(sg, own_h, bound, t, ps, as, r, hr0, hw0, P, cont)
    case Fl.Op.fun{+f, +as} +hr0 +hw0:
      +hf_in : FnGood(sg, own_h, bound, t, ps, f) = (K.and.l(FnRefOk(f, sg, own_h, bound), FlAtomsRefOk(as, sg, own_h, bound), hr0),
        K.and.l(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Atoms.homes(as, r), t, ps), hw0))
      fl.atoms.to.ok(sg, own_h, bound, t, ps, as, r,
        K.and.r(FnRefOk(f, sg, own_h, bound), FlAtomsRefOk(as, sg, own_h, bound), hr0),
        K.and.r(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Atoms.homes(as, r), t, ps), hw0),
        P, has => hwr => cont((hf_in, has), hwr))
    case Fl.Op.exp{+f, +as} +hr0 +hw0:
      +hf_in : FnGood(sg, own_h, bound, t, ps, f) = (K.and.l(FnRefOk(f, sg, own_h, bound), FlAtomsRefOk(as, sg, own_h, bound), hr0),
        K.and.l(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Atoms.homes(as, r), t, ps), hw0))
      fl.atoms.to.ok(sg, own_h, bound, t, ps, as, r,
        K.and.r(FnRefOk(f, sg, own_h, bound), FlAtomsRefOk(as, sg, own_h, bound), hr0),
        K.and.r(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Atoms.homes(as, r), t, ps), hw0),
        P, has => hwr => cont((hf_in, has), hwr))
    case Fl.Op.prim{_, _, _} hf _: K.ff(P, hf)
    case Fl.Op.pick{_, _, _, _, _} hf _: K.ff(P, hf)
    case Fl.Op.whole{_} hf _: K.ff(P, hf)

def fl.code.atom2(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  +a: Fl.Atom, +a2: Fl.Atom, +r: List<&2, Nt.Home>,
  +hr0: {FlAtomRefOk(a, sg, own_h, bound) && FlAtomRefOk(a2, sg, own_h, bound) == True{} : Bool},
  hw0: {Bp.Homes.within(Bp.Atom.homes(a, Bp.Atom.homes(a2, r)), t, ps) == True{} : Bool},
  -P: Type,
  cont: K.P2(Sr.FlAtomOk(g => FnGood(sg, own_h, bound, t, ps, g), a), Sr.FlAtomOk(g => FnGood(sg, own_h, bound, t, ps, g), a2)) -> {Bp.Homes.within(r, t, ps) == True{} : Bool} -> P) -> P:
  fl.atom.to.ok(sg, own_h, bound, t, ps, a, Bp.Atom.homes(a2, r),
    K.and.l(FlAtomRefOk(a, sg, own_h, bound), FlAtomRefOk(a2, sg, own_h, bound), hr0), hw0,
    P, ha => hw1 => fl.atom.to.ok(sg, own_h, bound, t, ps, a2, r,
      K.and.r(FlAtomRefOk(a, sg, own_h, bound), FlAtomRefOk(a2, sg, own_h, bound), hr0), hw1, P, hb => hwr => cont((ha, hb), hwr)))

def fl.code.ac(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  +a: Fl.Atom, +d: Fl.Code, +r: List<&2, Nt.Home>,
  +hr0: {FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(d, sg, own_h, bound) == True{} : Bool},
  hw0: {Bp.Homes.within(Bp.Atom.homes(a, Bp.Code.homes(d, r)), t, ps) == True{} : Bool},
  -P: Type,
  go_d: {FlCodeRefOk(d, sg, own_h, bound) == True{} : Bool} -> {Bp.Homes.within(Bp.Code.homes(d, r), t, ps) == True{} : Bool} -> (Sr.FlCodeOk(g => FnGood(sg, own_h, bound, t, ps, g), d) -> {Bp.Homes.within(r, t, ps) == True{} : Bool} -> P) -> P,
  cont: K.P2(Sr.FlAtomOk(g => FnGood(sg, own_h, bound, t, ps, g), a), Sr.FlCodeOk(g => FnGood(sg, own_h, bound, t, ps, g), d)) -> {Bp.Homes.within(r, t, ps) == True{} : Bool} -> P) -> P:
  fl.atom.to.ok(sg, own_h, bound, t, ps, a, Bp.Code.homes(d, r),
    K.and.l(FlAtomRefOk(a, sg, own_h, bound), FlCodeRefOk(d, sg, own_h, bound), hr0), hw0,
    P, ha => hw1 => go_d(K.and.r(FlAtomRefOk(a, sg, own_h, bound), FlCodeRefOk(d, sg, own_h, bound), hr0), hw1, hd => hwr => cont((ha, hd), hwr)))

def fl.code.to.ok(+sg: Nm.Trie<Nv.Sig>, +own_h: Nt.Home, +bound: Nat, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  c: Fl.Code, +r: List<&2, Nt.Home>,
  +href: {FlCodeRefOk(c, sg, own_h, bound) == True{} : Bool},
  +hwin: {Bp.Homes.within(Bp.Code.homes(c, r), t, ps) == True{} : Bool},
  -P: Type,
  cont: Sr.FlCodeOk(g => FnGood(sg, own_h, bound, t, ps, g), c) -> {Bp.Homes.within(r, t, ps) == True{} : Bool} -> P) -> P:
  match c href hwin:
    case Fl.Code.op{+o, +d} +hr0 hw0:
      fl.op.to.ok(sg, own_h, bound, t, ps, o, Bp.Code.homes(d, r),
        K.and.l(FlOpRefOk(o, sg, own_h, bound), FlCodeRefOk(d, sg, own_h, bound), hr0), hw0,
        P, ho => hw1 => fl.code.to.ok(sg, own_h, bound, t, ps, d, r,
          K.and.r(FlOpRefOk(o, sg, own_h, bound), FlCodeRefOk(d, sg, own_h, bound), hr0), hw1, P, hd => hwr => cont((ho, hd), hwr)))
    case Fl.Code.push{+f, +as, +d} +hr0 +hw0:
      +hr1 = K.and.l(FnRefOk(f, sg, own_h, bound) && FlAtomsRefOk(as, sg, own_h, bound), FlCodeRefOk(d, sg, own_h, bound), hr0)
      +hf_in : FnGood(sg, own_h, bound, t, ps, f) = (K.and.l(FnRefOk(f, sg, own_h, bound), FlAtomsRefOk(as, sg, own_h, bound), hr1),
        K.and.l(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Atoms.homes(as, Bp.Code.homes(d, r)), t, ps), hw0))
      fl.atoms.to.ok(sg, own_h, bound, t, ps, as, Bp.Code.homes(d, r),
        K.and.r(FnRefOk(f, sg, own_h, bound), FlAtomsRefOk(as, sg, own_h, bound), hr1),
        K.and.r(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Atoms.homes(as, Bp.Code.homes(d, r)), t, ps), hw0),
        P, has => hw1 => fl.code.to.ok(sg, own_h, bound, t, ps, d, r,
          K.and.r(FnRefOk(f, sg, own_h, bound) && FlAtomsRefOk(as, sg, own_h, bound), FlCodeRefOk(d, sg, own_h, bound), hr0), hw1,
          P, hd => hwr => cont((hf_in, (has, hd)), hwr)))
    case Fl.Code.open{+a, +d} hr0 hw0:
      fl.code.ac(sg, own_h, bound, t, ps, a, d, r, hr0, hw0, P, hr1 => hw1 => k => fl.code.to.ok(sg, own_h, bound, t, ps, d, r, hr1, hw1, P, k), cont)
    case Fl.Code.split{_, +a, +d} hr0 hw0:
      fl.code.ac(sg, own_h, bound, t, ps, a, d, r, hr0, hw0, P, hr1 => hw1 => k => fl.code.to.ok(sg, own_h, bound, t, ps, d, r, hr1, hw1, P, k), cont)
    case Fl.Code.unpair{+a, +d} hr0 hw0:
      fl.code.ac(sg, own_h, bound, t, ps, a, d, r, hr0, hw0, P, hr1 => hw1 => k => fl.code.to.ok(sg, own_h, bound, t, ps, d, r, hr1, hw1, P, k), cont)
    case Fl.Code.pair{_, +a, +d} hr0 hw0:
      fl.code.ac(sg, own_h, bound, t, ps, a, d, r, hr0, hw0, P, hr1 => hw1 => k => fl.code.to.ok(sg, own_h, bound, t, ps, d, r, hr1, hw1, P, k), cont)
    case Fl.Code.data{+a, +d} hr0 hw0:
      fl.code.ac(sg, own_h, bound, t, ps, a, d, r, hr0, hw0, P, hr1 => hw1 => k => fl.code.to.ok(sg, own_h, bound, t, ps, d, r, hr1, hw1, P, k), cont)
    case Fl.Code.rfl{+a, +d} hr0 hw0:
      fl.code.ac(sg, own_h, bound, t, ps, a, d, r, hr0, hw0, P, hr1 => hw1 => k => fl.code.to.ok(sg, own_h, bound, t, ps, d, r, hr1, hw1, P, k), cont)
    case Fl.Code.norm{+a, +d} hr0 hw0:
      fl.code.ac(sg, own_h, bound, t, ps, a, d, r, hr0, hw0, P, hr1 => hw1 => k => fl.code.to.ok(sg, own_h, bound, t, ps, d, r, hr1, hw1, P, k), cont)
    case Fl.Code.more{+a, +h, +m} +hr0 hw0:
      +hr1 = K.and.l(FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound), FlCodeRefOk(m, sg, own_h, bound), hr0)
      fl.atom.to.ok(sg, own_h, bound, t, ps, a, Bp.Code.homes(h, Bp.Code.homes(m, r)),
        K.and.l(FlAtomRefOk(a, sg, own_h, bound), FlCodeRefOk(h, sg, own_h, bound), hr1), hw0,
        P, ha => hw1 => fl.code.to.ok(sg, own_h, bound, t, ps, h, Bp.Code.homes(m, r),
          K.and.r(FlAtomRefOk(a, sg, own_h, bound), FlCodeRefOk(h, sg, own_h, bound), hr1), hw1,
          P, hh => hw2 => fl.code.to.ok(sg, own_h, bound, t, ps, m, r,
            K.and.r(FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound), FlCodeRefOk(m, sg, own_h, bound), hr0), hw2,
            P, hm => hwr => cont((ha, (hh, hm)), hwr))))
    case Fl.Code.mat{+a, _, +h, +m} +hr0 hw0:
      +hr1 = K.and.l(FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound), FlCodeRefOk(m, sg, own_h, bound), hr0)
      fl.atom.to.ok(sg, own_h, bound, t, ps, a, Bp.Code.homes(h, Bp.Code.homes(m, r)),
        K.and.l(FlAtomRefOk(a, sg, own_h, bound), FlCodeRefOk(h, sg, own_h, bound), hr1), hw0,
        P, ha => hw1 => fl.code.to.ok(sg, own_h, bound, t, ps, h, Bp.Code.homes(m, r),
          K.and.r(FlAtomRefOk(a, sg, own_h, bound), FlCodeRefOk(h, sg, own_h, bound), hr1), hw1,
          P, hh => hw2 => fl.code.to.ok(sg, own_h, bound, t, ps, m, r,
            K.and.r(FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound), FlCodeRefOk(m, sg, own_h, bound), hr0), hw2,
            P, hm => hwr => cont((ha, (hh, hm)), hwr))))
    case Fl.Code.arm{+a, _, _, +h, +o, +m} +hr0 hw0:
      +hr1 = K.and.l((FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound)) && FlCodeRefOk(o, sg, own_h, bound), FlCodeRefOk(m, sg, own_h, bound), hr0)
      +hr2 = K.and.l(FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound), FlCodeRefOk(o, sg, own_h, bound), hr1)
      fl.atom.to.ok(sg, own_h, bound, t, ps, a, Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))),
        K.and.l(FlAtomRefOk(a, sg, own_h, bound), FlCodeRefOk(h, sg, own_h, bound), hr2), hw0,
        P, ha => hw1 => fl.code.to.ok(sg, own_h, bound, t, ps, h, Bp.Code.homes(o, Bp.Code.homes(m, r)),
          K.and.r(FlAtomRefOk(a, sg, own_h, bound), FlCodeRefOk(h, sg, own_h, bound), hr2), hw1,
          P, hh => hw2 => fl.code.to.ok(sg, own_h, bound, t, ps, o, Bp.Code.homes(m, r),
            K.and.r(FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound), FlCodeRefOk(o, sg, own_h, bound), hr1), hw2,
            P, ho => hw3 => fl.code.to.ok(sg, own_h, bound, t, ps, m, r,
              K.and.r((FlAtomRefOk(a, sg, own_h, bound) && FlCodeRefOk(h, sg, own_h, bound)) && FlCodeRefOk(o, sg, own_h, bound), FlCodeRefOk(m, sg, own_h, bound), hr0), hw3,
              P, hm => hwr => cont((ha, (hh, (ho, hm))), hwr)))))
    case Fl.Code.num{_, _, _, _} hf _: K.ff(P, hf)
    case Fl.Code.test{_, _, _, _, _} hf _: K.ff(P, hf)
    case Fl.Code.len{_, _, _} hf _: K.ff(P, hf)
    case Fl.Code.at{_, _, _, _, _} hf _: K.ff(P, hf)
    case Fl.Code.put{_, _, _, _, _, _} hf _: K.ff(P, hf)
    case Fl.Code.ret{+a} hr0 hw0:
      fl.atom.to.ok(sg, own_h, bound, t, ps, a, r, hr0, hw0, P, cont)
    case Fl.Code.eval{+a} hr0 hw0:
      fl.atom.to.ok(sg, own_h, bound, t, ps, a, r, hr0, hw0, P, cont)
    case Fl.Code.app{_, +f, +x} hr0 hw0:
      fl.code.atom2(sg, own_h, bound, t, ps, f, x, r, hr0, hw0, P, cont)
    case Fl.Code.apply{_, +f, +p} hr0 hw0:
      fl.code.atom2(sg, own_h, bound, t, ps, f, p, r, hr0, hw0, P, cont)
    case Fl.Code.jump{+f, +as} +hr0 +hw0:
      +hf_in : FnGood(sg, own_h, bound, t, ps, f) = (K.and.l(FnRefOk(f, sg, own_h, bound), FlAtomsRefOk(as, sg, own_h, bound), hr0),
        K.and.l(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Atoms.homes(as, r), t, ps), hw0))
      fl.atoms.to.ok(sg, own_h, bound, t, ps, as, r,
        K.and.r(FnRefOk(f, sg, own_h, bound), FlAtomsRefOk(as, sg, own_h, bound), hr0),
        K.and.r(Bool.or(Bool.not(Bp.Home.is_known(Bp.Fn.home(f), t)), Fs.Parts.has(ps, Bp.Fn.home(f))), Bp.Homes.within(Bp.Atoms.homes(as, r), t, ps), hw0),
        P, has => hwr => cont((hf_in, has), hwr))
    case Fl.Code.min{+a, +b0} hr0 hw0:
      fl.code.atom2(sg, own_h, bound, t, ps, a, b0, r, hr0, hw0, P, cont)
    case Fl.Code.stuck{} _ hw0: cont(Unit{}, hw0)
