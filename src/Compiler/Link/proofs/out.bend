# Link: properties of Object's output buffer (x86-64)
# ===================================================
#
# Tracks three invariants across Object/impl.bend's x86-64 emitters:
#   1. tables preservation (for walk_obj, prog_names, prog_tabs)
#   2. exact byte-count invariant Seq.size(seq(o)) == size(o) (for walk_sound)
#   3. upper bounds on emitted byte counts (for status_code, status_most)

import Base
import ../../shared/wasm/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ./num_nat.bend as T

# Accessors & size invariant
# --------------------------

def seq(o: Ob.Out) -> Ob.Seq:
  match o:
    case Ob.Out{m, w, ps, _, _}:
      Ob.Wait.seq(m, w, ps)

def parts(o: Ob.Out) -> List<&2, Ob.Part>:
  Ob.Seq.flat(seq(o), Nil{})

def tabs(o: Ob.Out) -> Ob.Tables:
  match o:
    case Ob.Out{_, _, _, _, t}:
      t

def size(o: Ob.Out) -> Nat:
  match o:
    case Ob.Out{_, _, _, z, _}:
      z

def Seq.size(s: Ob.Seq) -> Nat:
  match s:
    case Ob.Seq.nil{}:
      0n
    case Ob.Seq.snoc{a, p}:
      Nat.add(Ob.Part.size(p), Seq.size(a))
    case Ob.Seq.cat{a, b}:
      Nat.add(Seq.size(a), Seq.size(b))

def Parts.size(ps: List<&2, Ob.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, rest}:
      Nat.add(Ob.Part.size(p), Parts.size(rest))

def flat.size(s: Ob.Seq, +r: List<&2, Ob.Part>) -> {Parts.size(Ob.Seq.flat(s, r)) == Nat.add(Seq.size(s), Parts.size(r)) : Nat}:
  match s:
    case Ob.Seq.nil{}:
      {==}
    case Ob.Seq.snoc{+a, +p}:
      Equal.trans(Nat, Nat.add(Ob.Part.size(p), Parts.size(Ob.Seq.flat(a, r))), Nat.add(Ob.Part.size(p), Nat.add(Seq.size(a), Parts.size(r))), Nat.add(Nat.add(Ob.Part.size(p), Seq.size(a)), Parts.size(r)),
        Equal.cong(Nat, Nat, x => Nat.add(Ob.Part.size(p), x), Parts.size(Ob.Seq.flat(a, r)), Nat.add(Seq.size(a), Parts.size(r)), flat.size(a, r)),
        Equal.sym(Nat, Nat.add(Nat.add(Ob.Part.size(p), Seq.size(a)), Parts.size(r)), Nat.add(Ob.Part.size(p), Nat.add(Seq.size(a), Parts.size(r))), K.add.assoc(Ob.Part.size(p), Seq.size(a), Parts.size(r))))
    case Ob.Seq.cat{+a, +b}:
      Equal.trans(Nat, Parts.size(Ob.Seq.flat(b, Ob.Seq.flat(a, r))), Nat.add(Seq.size(b), Parts.size(Ob.Seq.flat(a, r))), Nat.add(Nat.add(Seq.size(a), Seq.size(b)), Parts.size(r)),
        flat.size(b, Ob.Seq.flat(a, r)),
        Equal.trans(Nat, Nat.add(Seq.size(b), Parts.size(Ob.Seq.flat(a, r))), Nat.add(Seq.size(b), Nat.add(Seq.size(a), Parts.size(r))), Nat.add(Nat.add(Seq.size(a), Seq.size(b)), Parts.size(r)),
          Equal.cong(Nat, Nat, x => Nat.add(Seq.size(b), x), Parts.size(Ob.Seq.flat(a, r)), Nat.add(Seq.size(a), Parts.size(r)), flat.size(a, r)),
          Equal.trans(Nat, Nat.add(Seq.size(b), Nat.add(Seq.size(a), Parts.size(r))), Nat.add(Seq.size(a), Nat.add(Seq.size(b), Parts.size(r))), Nat.add(Nat.add(Seq.size(a), Seq.size(b)), Parts.size(r)),
            K.add.swap(Seq.size(a), Seq.size(b), Parts.size(r)),
            Equal.sym(Nat, Nat.add(Nat.add(Seq.size(a), Seq.size(b)), Parts.size(r)), Nat.add(Seq.size(a), Nat.add(Seq.size(b), Parts.size(r))), K.add.assoc(Seq.size(a), Seq.size(b), Parts.size(r))))))

def Ok(o: Ob.Out) -> Data:
  {Seq.size(seq(o)) == size(o) : Nat}

def ok.parts(+o: Ob.Out, h: Ok(o)) -> {Parts.size(parts(o)) == size(o) : Nat}:
  Equal.trans(Nat, Parts.size(Ob.Seq.flat(seq(o), Nil{})), Nat.add(Seq.size(seq(o)), 0n), size(o),
    flat.size(seq(o), Nil{}),
    Equal.trans(Nat, Nat.add(Seq.size(seq(o)), 0n), Seq.size(seq(o)), size(o), K.add.zero(Seq.size(seq(o))), h))

# Pure byte-writing transitions
# -----------------------------
#
# Pure(a, b, k): b has the same tables as a, preserves Ok, and size(b) <= k + size(a).

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def T2(-A: Type, -B: Type) -> Type:
  Sigma<&1, &1, A, _ => B>

def Pure(-a: Ob.Out, -b: Ob.Out, -k: Nat) -> Type:
  T2({tabs(b) == tabs(a) : Ob.Tables}, T2(Ok(a) -> Ok(b), Le(size(b), Nat.add(k, size(a)))))

def le.mono.l(+a: Nat, +b: Nat, +c: Nat, h: Le(a, b)) -> Le(Nat.add(a, c), Nat.add(b, c)):
  %K.add.comm(c, a) : Le(_, Nat.add(b, c))
  %K.add.comm(c, b) : Le(Nat.add(c, a), _)
  K.le.mono(c, a, b, h)

def le.two(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Le(a, b), g: Le(c, d)) -> Le(Nat.add(a, c), Nat.add(b, d)):
  K.le.trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d), le.mono.l(a, b, c, h), K.le.mono(b, c, d, g))

def swap(+n: Nat, +m: Nat, +a: Nat) -> {Nat.add(m, Nat.add(n, a)) == Nat.add(Nat.add(n, m), a) : Nat}:
  Equal.trans(Nat, Nat.add(m, Nat.add(n, a)), Nat.add(n, Nat.add(m, a)), Nat.add(Nat.add(n, m), a), K.add.swap(n, m, a),
    Equal.sym(Nat, Nat.add(Nat.add(n, m), a), Nat.add(n, Nat.add(m, a)), K.add.assoc(n, m, a)))

def pure.id(+o: Ob.Out) -> Pure(o, o, 0n):
  ({==}, (h => h, K.le.refl(size(o))))

def pure.weaken(+a: Ob.Out, +b: Ob.Out, +k: Nat, +m: Nat, h: Pure(a, b, k), le: Le(k, m)) -> Pure(a, b, m):
  (ht, (ho, hs)) = h
  (ht, (ho, K.le.trans(size(b), Nat.add(k, size(a)), Nat.add(m, size(a)), hs, le.mono.l(k, m, size(a), le))))

def pure.then(+a: Ob.Out, +b: Ob.Out, +c: Ob.Out, +k1: Nat, +k2: Nat, p: Pure(a, b, k1), q: Pure(b, c, k2)) -> Pure(a, c, Nat.add(k1, k2)):
  (pt, (po, ps)) = p
  (qt, (qo, qs)) = q
  (Equal.trans(Ob.Tables, tabs(c), tabs(b), tabs(a), qt, pt),
    (h => qo(po(h)),
     K.le.trans(size(c), Nat.add(k2, size(b)), Nat.add(Nat.add(k1, k2), size(a)), qs,
       (%swap(k1, k2, size(a)) : Le(Nat.add(k2, size(b)), _); K.le.mono(k2, size(b), Nat.add(k1, size(a)), ps)))))

def pure.if(c: Bool, -a: Ob.Out -> Ob.Out, -b: Ob.Out -> Ob.Out, +o: Ob.Out, +k: Nat, fa: Pure(o, a(o), k), fb: Pure(o, b(o), k)) -> Pure(o, Ob.If.out(c, a, b, o), k):
  match c:
    case True{}:
      fa
    case False{}:
      fb

def pure.byte(+b: U32, o: Ob.Out) -> Pure(o, Ob.Out.byte(b, o), 1n):
  match o:
    case Ob.Out{0n, _, +ps, +z, _}:
      ({==}, (h => Equal.cong(Nat, Nat, x => 1n+x, Seq.size(ps), z, h), K.le.refl(1n+z)))
    case Ob.Out{1n, _, +ps, +z, _}:
      ({==}, (h => Equal.cong(Nat, Nat, x => 1n+x, 1n+Seq.size(ps), z, h), K.le.refl(1n+z)))
    case Ob.Out{2n, _, +ps, +z, _}:
      ({==}, (h => Equal.cong(Nat, Nat, x => 1n+x, 2n+Seq.size(ps), z, h), K.le.refl(1n+z)))
    case Ob.Out{3n+_, _, +ps, +z, _}:
      ({==}, (h => Equal.cong(Nat, Nat, x => 1n+x, 3n+Seq.size(ps), z, h), K.le.refl(1n+z)))

def pure.u32(+x: U32, +o: Ob.Out) -> Pure(o, Ob.Out.u32(x, o), 4n):
  +o1 = Ob.Out.byte(x, o)
  +o2 = Ob.Out.byte(U32.shrn(x, 8n), o1)
  +o3 = Ob.Out.byte(U32.shrn(x, 16n), o2)
  pure.then(o, o1, Ob.Out.byte(U32.shrn(x, 24n), o3), 1n, 3n, pure.byte(x, o),
    pure.then(o1, o2, Ob.Out.byte(U32.shrn(x, 24n), o3), 1n, 2n, pure.byte(U32.shrn(x, 8n), o1),
      pure.then(o2, o3, Ob.Out.byte(U32.shrn(x, 24n), o3), 1n, 1n, pure.byte(U32.shrn(x, 16n), o2), pure.byte(U32.shrn(x, 24n), o3))))

def pure.u64(+lo: U32, +hi: U32, +o: Ob.Out) -> Pure(o, Ob.Out.u64(lo, hi, o), 8n):
  pure.then(o, Ob.Out.u32(lo, o), Ob.Out.u32(hi, Ob.Out.u32(lo, o)), 4n, 4n, pure.u32(lo, o), pure.u32(hi, Ob.Out.u32(lo, o)))

def pure.bytes(bs: List<&2, U32>, +o: Ob.Out) -> Pure(o, Ob.Out.bytes(bs, o), List.length(&2, U32, bs)):
  match bs:
    case Nil{}:
      pure.id(o)
    case Con{+b, +rest}:
      pure.then(o, Ob.Out.byte(b, o), Ob.Out.bytes(rest, Ob.Out.byte(b, o)), 1n, List.length(&2, U32, rest), pure.byte(b, o), pure.bytes(rest, Ob.Out.byte(b, o)))

# Out.part and Out.cat preserve Ok
# --------------------------------

def part.ok(r: Ob.Named, +n: Nat, +w: U32, +ps: Ob.Seq, +z: Nat, h: {Seq.size(Ob.Wait.seq(n, w, ps)) == z : Nat}) -> Ok(Ob.Out.part(r, n, w, ps, z)):
  match r:
    case Ob.Named{+p, _}:
      Equal.cong(Nat, Nat, x => Nat.add(Ob.Part.size(p), x), Seq.size(Ob.Wait.seq(n, w, ps)), z, h)

def label.ok(+k: List<&2, Word(8n)>, f: Ob.Place -> Ob.Part, o: Ob.Out, h: Ok(o)) -> Ok(Ob.Out.label(k, f, o)):
  match o:
    case Ob.Out{+n, +w, +ps, +z, +t}:
      part.ok(Ob.Tables.label(k, t, f), n, w, ps, z, h)

def def.ok(+s: Nt.Side, +k: List<&2, Word(8n)>, f: Ob.Place -> Ob.Part, o: Ob.Out, h: Ok(o)) -> Ok(Ob.Out.def(s, k, f, o)):
  match o:
    case Ob.Out{+n, +w, +ps, +z, +t}:
      part.ok(Ob.Tables.def(s, k, t, f), n, w, ps, z, h)

def cat.ok(a: Ob.Out, b: Ob.Out, ha: Ok(a), hb: Ok(b)) -> Ok(Ob.Out.cat(a, b)):
  match a b:
    case Ob.Out{+na, +wa, +psa, +sa, _} Ob.Out{+nb, +wb, +psb, +sb, _}:
      Equal.trans(Nat, Nat.add(Seq.size(Ob.Wait.seq(na, wa, psa)), Seq.size(Ob.Wait.seq(nb, wb, psb))), Nat.add(sa, Seq.size(Ob.Wait.seq(nb, wb, psb))), Nat.add(sa, sb),
        Equal.cong(Nat, Nat, x => Nat.add(x, Seq.size(Ob.Wait.seq(nb, wb, psb))), Seq.size(Ob.Wait.seq(na, wa, psa)), sa, ha),
        Equal.cong(Nat, Nat, y => Nat.add(sa, y), Seq.size(Ob.Wait.seq(nb, wb, psb)), sb, hb))

def cat.tabs(a: Ob.Out, b: Ob.Out) -> {tabs(Ob.Out.cat(a, b)) == tabs(b) : Ob.Tables}:
  match a b:
    case Ob.Out{_, _, _, _, _} Ob.Out{_, _, _, _, _}:
      {==}

def cat.size(a: Ob.Out, b: Ob.Out) -> {size(Ob.Out.cat(a, b)) == Nat.add(size(a), size(b)) : Nat}:
  match a b:
    case Ob.Out{_, _, _, _, _} Ob.Out{_, _, _, _, _}:
      {==}

# Low-level x86-64 encoders are Pure
# ----------------------------------

def pure.rex_opt(+r: U32, +x: U32, +b: U32, +o: Ob.Out) -> Pure(o, Ob.Rex.opt(r, x, b, o), 1n):
  +v = Ob.Rex(0, r, x, b)
  pure.if(U32.is_eq(v, 64), o1 => o1, o1 => Ob.Out.byte(v, o1), o, 1n, pure.weaken(o, o, 0n, 1n, pure.id(o), {==}), pure.byte(v, o))

def pure.rr64(+op: U32, +dst: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.rr64(op, dst, src, o), 3n):
  +o1 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), o)
  +o2 = Ob.Out.byte(op, o1)
  pure.then(o, o1, Ob.Out.byte(Ob.ModRM(3, src, dst), o2), 1n, 2n, pure.byte(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), o),
    pure.then(o1, o2, Ob.Out.byte(Ob.ModRM(3, src, dst), o2), 1n, 1n, pure.byte(op, o1), pure.byte(Ob.ModRM(3, src, dst), o2)))

def pure.rr32(+op: U32, +dst: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.rr32(op, dst, src, o), 3n):
  +o1 = Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o)
  +o2 = Ob.Out.byte(op, o1)
  pure.then(o, o1, Ob.Out.byte(Ob.ModRM(3, src, dst), o2), 1n, 2n, pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o),
    pure.then(o1, o2, Ob.Out.byte(Ob.ModRM(3, src, dst), o2), 1n, 1n, pure.byte(op, o1), pure.byte(Ob.ModRM(3, src, dst), o2)))

def pure.mov64(+dst: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.mov64(dst, src, o), 3n):
  pure.if(U32.is_eq(dst, src), o1 => o1, o1 => Ob.X.rr64(137, dst, src, o1), o, 3n, pure.weaken(o, o, 0n, 3n, pure.id(o), {==}), pure.rr64(137, dst, src, o))

def pure.mov32(+dst: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.mov32(dst, src, o), 3n):
  pure.rr32(137, dst, src, o)

def pure.movsxd(+dst: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.movsxd(dst, src, o), 3n):
  +o1 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), o)
  +o2 = Ob.Out.byte(99, o1)
  pure.then(o, o1, Ob.Out.byte(Ob.ModRM(3, dst, src), o2), 1n, 2n, pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), o),
    pure.then(o1, o2, Ob.Out.byte(Ob.ModRM(3, dst, src), o2), 1n, 1n, pure.byte(99, o1), pure.byte(Ob.ModRM(3, dst, src), o2)))

def pure.imul64(+dst: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.imul64(dst, src, o), 4n):
  +o1 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), o)
  +o2 = Ob.Out.byte(15, o1)
  +o3 = Ob.Out.byte(175, o2)
  pure.then(o, o1, Ob.Out.byte(Ob.ModRM(3, dst, src), o3), 1n, 3n, pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), o),
    pure.then(o1, o2, Ob.Out.byte(Ob.ModRM(3, dst, src), o3), 1n, 2n, pure.byte(15, o1),
      pure.then(o2, o3, Ob.Out.byte(Ob.ModRM(3, dst, src), o3), 1n, 1n, pure.byte(175, o2), pure.byte(Ob.ModRM(3, dst, src), o3))))

def pure.imul32(+dst: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.imul32(dst, src, o), 4n):
  +o1 = Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o)
  +o2 = Ob.Out.byte(15, o1)
  +o3 = Ob.Out.byte(175, o2)
  pure.then(o, o1, Ob.Out.byte(Ob.ModRM(3, dst, src), o3), 1n, 3n, pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o),
    pure.then(o1, o2, Ob.Out.byte(Ob.ModRM(3, dst, src), o3), 1n, 2n, pure.byte(15, o1),
      pure.then(o2, o3, Ob.Out.byte(Ob.ModRM(3, dst, src), o3), 1n, 1n, pure.byte(175, o2), pure.byte(Ob.ModRM(3, dst, src), o3))))

def pure.cmove(+dst: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.cmove(dst, src, o), 4n):
  +o1 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), o)
  +o2 = Ob.Out.byte(15, o1)
  +o3 = Ob.Out.byte(68, o2)
  pure.then(o, o1, Ob.Out.byte(Ob.ModRM(3, dst, src), o3), 1n, 3n, pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), o),
    pure.then(o1, o2, Ob.Out.byte(Ob.ModRM(3, dst, src), o3), 1n, 2n, pure.byte(15, o1),
      pure.then(o2, o3, Ob.Out.byte(Ob.ModRM(3, dst, src), o3), 1n, 1n, pure.byte(68, o2), pure.byte(Ob.ModRM(3, dst, src), o3))))

def pure.setcc(+cc: U32, +dst: U32, +o: Ob.Out) -> Pure(o, Ob.X.setcc(cc, dst, o), 8n):
  +o1 = Ob.Out.byte(65, o)
  +o2 = Ob.Out.byte(15, o1)
  +o3 = Ob.Out.byte(cc, o2)
  +o4 = Ob.Out.byte(195, o3)
  +o5 = Ob.Out.byte(Ob.Rex(0, Ob.Reg.hi(dst), 0, 1), o4)
  +o6 = Ob.Out.byte(15, o5)
  +o7 = Ob.Out.byte(182, o6)
  +o8 = Ob.Out.byte(Ob.ModRM(3, dst, 3), o7)
  pure.then(o, o1, o8, 1n, 7n, pure.byte(65, o),
    pure.then(o1, o2, o8, 1n, 6n, pure.byte(15, o1),
      pure.then(o2, o3, o8, 1n, 5n, pure.byte(cc, o2),
        pure.then(o3, o4, o8, 1n, 4n, pure.byte(195, o3),
          pure.then(o4, o5, o8, 1n, 3n, pure.byte(Ob.Rex(0, Ob.Reg.hi(dst), 0, 1), o4),
            pure.then(o5, o6, o8, 1n, 2n, pure.byte(15, o5),
              pure.then(o6, o7, o8, 1n, 1n, pure.byte(182, o6), pure.byte(Ob.ModRM(3, dst, 3), o7))))))))

def pure.div64(+src: U32, +o: Ob.Out) -> Pure(o, Ob.X.div64(src, o), 3n):
  +o1 = Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(src)), o)
  +o2 = Ob.Out.byte(247, o1)
  pure.then(o, o1, Ob.Out.byte(Ob.ModRM(3, 6, src), o2), 1n, 2n, pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(src)), o),
    pure.then(o1, o2, Ob.Out.byte(Ob.ModRM(3, 6, src), o2), 1n, 1n, pure.byte(247, o1), pure.byte(Ob.ModRM(3, 6, src), o2)))

def pure.shift64(+ext: U32, +dst: U32, +o: Ob.Out) -> Pure(o, Ob.X.shift64(ext, dst, o), 3n):
  +o1 = Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst)), o)
  +o2 = Ob.Out.byte(211, o1)
  pure.then(o, o1, Ob.Out.byte(Ob.ModRM(3, ext, dst), o2), 1n, 2n, pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst)), o),
    pure.then(o1, o2, Ob.Out.byte(Ob.ModRM(3, ext, dst), o2), 1n, 1n, pure.byte(211, o1), pure.byte(Ob.ModRM(3, ext, dst), o2)))

def pure.shift32(+ext: U32, +dst: U32, +o: Ob.Out) -> Pure(o, Ob.X.shift32(ext, dst, o), 3n):
  +o1 = Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o)
  +o2 = Ob.Out.byte(211, o1)
  pure.then(o, o1, Ob.Out.byte(Ob.ModRM(3, ext, dst), o2), 1n, 2n, pure.rex_opt(0, 0, Ob.Reg.hi(dst), o),
    pure.then(o1, o2, Ob.Out.byte(Ob.ModRM(3, ext, dst), o2), 1n, 1n, pure.byte(211, o1), pure.byte(Ob.ModRM(3, ext, dst), o2)))

def pure.shift_sz(+is64: Bool, +ext: U32, +dst: U32, +o: Ob.Out) -> Pure(o, Ob.X.shift.sz(is64, ext, dst, o), 3n):
  pure.if(is64, o1 => Ob.X.shift64(ext, dst, o1), o1 => Ob.X.shift32(ext, dst, o1), o, 3n, pure.shift64(ext, dst, o), pure.shift32(ext, dst, o))

def pure.imm32(+dst: U32, +lo: U32, +o: Ob.Out) -> Pure(o, Ob.X.imm32(dst, lo, o), 6n):
  +o1 = Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o)
  +o2 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o1)
  pure.then(o, o1, Ob.Out.u32(lo, o2), 1n, 5n, pure.rex_opt(0, 0, Ob.Reg.hi(dst), o),
    pure.then(o1, o2, Ob.Out.u32(lo, o2), 1n, 4n, pure.byte(U32.add(184, Ob.Reg.lo(dst)), o1), pure.u32(lo, o2)))

def pure.imm64(+dst: U32, +lo: U32, +hi: U32, +o: Ob.Out) -> Pure(o, Ob.X.imm64(dst, lo, hi, o), 10n):
  +o1 = Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst)), o)
  +o2 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o1)
  pure.then(o, o1, Ob.Out.u64(lo, hi, o2), 1n, 9n, pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst)), o),
    pure.then(o1, o2, Ob.Out.u64(lo, hi, o2), 1n, 8n, pure.byte(U32.add(184, Ob.Reg.lo(dst)), o1), pure.u64(lo, hi, o2)))

def pure.imm(+dst: U32, +hi: U32, +lo: U32, +o: Ob.Out) -> Pure(o, Ob.X.imm(dst, hi, lo, o), 10n):
  pure.if(U32.is_zero(hi), o1 => Ob.X.imm32(dst, lo, o1), o1 => Ob.X.imm64(dst, lo, hi, o1), o, 10n,
    pure.weaken(o, Ob.X.imm32(dst, lo, o), 6n, 10n, pure.imm32(dst, lo, o), {==}), pure.imm64(dst, lo, hi, o))

def pure.load_base(+dst: U32, +base: U32, +disp: U32, +o: Ob.Out) -> Pure(o, Ob.X.load_base(dst, base, disp, o), 7n):
  +o1 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(base)), o)
  +o2 = Ob.Out.byte(139, o1)
  +o3 = Ob.Out.byte(Ob.ModRM(2, dst, base), o2)
  pure.then(o, o1, Ob.Out.u32(disp, o3), 1n, 6n, pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(base)), o),
    pure.then(o1, o2, Ob.Out.u32(disp, o3), 1n, 5n, pure.byte(139, o1),
      pure.then(o2, o3, Ob.Out.u32(disp, o3), 1n, 4n, pure.byte(Ob.ModRM(2, dst, base), o2), pure.u32(disp, o3))))

def pure.store_base(+base: U32, +disp: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.store_base(base, disp, src, o), 7n):
  +o1 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(base)), o)
  +o2 = Ob.Out.byte(137, o1)
  +o3 = Ob.Out.byte(Ob.ModRM(2, src, base), o2)
  pure.then(o, o1, Ob.Out.u32(disp, o3), 1n, 6n, pure.byte(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(base)), o),
    pure.then(o1, o2, Ob.Out.u32(disp, o3), 1n, 5n, pure.byte(137, o1),
      pure.then(o2, o3, Ob.Out.u32(disp, o3), 1n, 4n, pure.byte(Ob.ModRM(2, src, base), o2), pure.u32(disp, o3))))

def pure.load_idx(+dst: U32, +base: U32, +idx: U32, +disp: U32, +o: Ob.Out) -> Pure(o, Ob.X.load_idx(dst, base, idx, disp, o), 8n):
  +o1 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(idx), Ob.Reg.hi(base)), o)
  +o2 = Ob.Out.byte(139, o1)
  +o3 = Ob.Out.byte(Ob.ModRM(2, dst, 4), o2)
  +o4 = Ob.Out.byte(Ob.Sib(0, idx, base), o3)
  pure.then(o, o1, Ob.Out.u32(disp, o4), 1n, 7n, pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(idx), Ob.Reg.hi(base)), o),
    pure.then(o1, o2, Ob.Out.u32(disp, o4), 1n, 6n, pure.byte(139, o1),
      pure.then(o2, o3, Ob.Out.u32(disp, o4), 1n, 5n, pure.byte(Ob.ModRM(2, dst, 4), o2),
        pure.then(o3, o4, Ob.Out.u32(disp, o4), 1n, 4n, pure.byte(Ob.Sib(0, idx, base), o3), pure.u32(disp, o4)))))

def pure.store_idx(+base: U32, +idx: U32, +disp: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.X.store_idx(base, idx, disp, src, o), 8n):
  +o1 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(idx), Ob.Reg.hi(base)), o)
  +o2 = Ob.Out.byte(137, o1)
  +o3 = Ob.Out.byte(Ob.ModRM(2, src, 4), o2)
  +o4 = Ob.Out.byte(Ob.Sib(0, idx, base), o3)
  pure.then(o, o1, Ob.Out.u32(disp, o4), 1n, 7n, pure.byte(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(idx), Ob.Reg.hi(base)), o),
    pure.then(o1, o2, Ob.Out.u32(disp, o4), 1n, 6n, pure.byte(137, o1),
      pure.then(o2, o3, Ob.Out.u32(disp, o4), 1n, 5n, pure.byte(Ob.ModRM(2, src, 4), o2),
        pure.then(o3, o4, Ob.Out.u32(disp, o4), 1n, 4n, pure.byte(Ob.Sib(0, idx, base), o3), pure.u32(disp, o4)))))

def pure.push(+r: U32, +o: Ob.Out) -> Pure(o, Ob.X.push(r, o), 2n):
  +o1 = Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)
  pure.then(o, o1, Ob.Out.byte(U32.add(80, Ob.Reg.lo(r)), o1), 1n, 1n, pure.rex_opt(0, 0, Ob.Reg.hi(r), o), pure.byte(U32.add(80, Ob.Reg.lo(r)), o1))

def pure.pop(+r: U32, +o: Ob.Out) -> Pure(o, Ob.X.pop(r, o), 2n):
  +o1 = Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)
  pure.then(o, o1, Ob.Out.byte(U32.add(88, Ob.Reg.lo(r)), o1), 1n, 1n, pure.rex_opt(0, 0, Ob.Reg.hi(r), o), pure.byte(U32.add(88, Ob.Reg.lo(r)), o1))

def pure.load_rbp_far(+dst: U32, +slot: U32, +o: Ob.Out) -> Pure(o, Ob.X.load_rbp_far(dst, slot, o), 15n):
  +o1 = Ob.X.imm64(dst, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o)
  +o2 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(dst), 0), o1)
  +o3 = Ob.Out.byte(139, o2)
  +o4 = Ob.Out.byte(Ob.ModRM(1, dst, 4), o3)
  +o5 = Ob.Out.byte(Ob.Sib(0, dst, 5), o4)
  pure.then(o, o1, Ob.Out.byte(0, o5), 10n, 5n, pure.imm64(dst, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o),
    pure.then(o1, o2, Ob.Out.byte(0, o5), 1n, 4n, pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(dst), 0), o1),
      pure.then(o2, o3, Ob.Out.byte(0, o5), 1n, 3n, pure.byte(139, o2),
        pure.then(o3, o4, Ob.Out.byte(0, o5), 1n, 2n, pure.byte(Ob.ModRM(1, dst, 4), o3),
          pure.then(o4, o5, Ob.Out.byte(0, o5), 1n, 1n, pure.byte(Ob.Sib(0, dst, 5), o4), pure.byte(0, o5))))))

def pure.load_rbp(+dst: U32, +slot: U32, +o: Ob.Out) -> Pure(o, Ob.X.load_rbp(dst, slot, o), 15n):
  pure.if(U32.is_lt(slot, 268435456),
    o1 => Ob.X.load_base(dst, Ob.R.rbp(), Ob.Neg8.lo(slot), o1),
    o1 => Ob.X.load_rbp_far(dst, slot, o1), o, 15n,
    pure.weaken(o, Ob.X.load_base(dst, Ob.R.rbp(), Ob.Neg8.lo(slot), o), 7n, 15n, pure.load_base(dst, Ob.R.rbp(), Ob.Neg8.lo(slot), o), {==}),
    pure.load_rbp_far(dst, slot, o))

def pure.store_rbp_far(+src: U32, +tmp: U32, +slot: U32, +o: Ob.Out) -> Pure(o, Ob.X.store_rbp_far(src, tmp, slot, o), 15n):
  +o1 = Ob.X.imm64(tmp, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o)
  +o2 = Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(tmp), 0), o1)
  +o3 = Ob.Out.byte(137, o2)
  +o4 = Ob.Out.byte(Ob.ModRM(1, src, 4), o3)
  +o5 = Ob.Out.byte(Ob.Sib(0, tmp, 5), o4)
  pure.then(o, o1, Ob.Out.byte(0, o5), 10n, 5n, pure.imm64(tmp, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o),
    pure.then(o1, o2, Ob.Out.byte(0, o5), 1n, 4n, pure.byte(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(tmp), 0), o1),
      pure.then(o2, o3, Ob.Out.byte(0, o5), 1n, 3n, pure.byte(137, o2),
        pure.then(o3, o4, Ob.Out.byte(0, o5), 1n, 2n, pure.byte(Ob.ModRM(1, src, 4), o3),
          pure.then(o4, o5, Ob.Out.byte(0, o5), 1n, 1n, pure.byte(Ob.Sib(0, tmp, 5), o4), pure.byte(0, o5))))))

def pure.store_rbp(+src: U32, +slot: U32, +o: Ob.Out) -> Pure(o, Ob.X.store_rbp(src, slot, o), 15n):
  +tmp = Ob.If.u32(U32.is_eq(src, 11), u => Ob.R.rbx(), u => Ob.R.r11())
  pure.if(U32.is_lt(slot, 268435456),
    o1 => Ob.X.store_base(Ob.R.rbp(), Ob.Neg8.lo(slot), src, o1),
    o1 => Ob.X.store_rbp_far(src, tmp, slot, o1), o, 15n,
    pure.weaken(o, Ob.X.store_base(Ob.R.rbp(), Ob.Neg8.lo(slot), src, o), 7n, 15n, pure.store_base(Ob.R.rbp(), Ob.Neg8.lo(slot), src, o), {==}),
    pure.store_rbp_far(src, tmp, slot, o))

def pure.load_slot(+ctx: Ob.Ctx, +d: U32, +dst: U32, +o: Ob.Out) -> Pure(o, Ob.Load.slot(ctx, d, dst, o), 15n):
  pure.if(U32.is_lt(d, 8), o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, Ob.Spill.slot(ctx, d), o1), o, 15n,
    pure.weaken(o, Ob.X.mov64(dst, Ob.Slot.reg(d), o), 3n, 15n, pure.mov64(dst, Ob.Slot.reg(d), o), {==}),
    pure.load_rbp(dst, Ob.Spill.slot(ctx, d), o))

def pure.store_slot(+ctx: Ob.Ctx, +d: U32, +src: U32, +o: Ob.Out) -> Pure(o, Ob.Store.slot(ctx, d, src, o), 15n):
  pure.if(U32.is_lt(d, 8), o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, Ob.Spill.slot(ctx, d), o1), o, 15n,
    pure.weaken(o, Ob.X.mov64(Ob.Slot.reg(d), src, o), 3n, 15n, pure.mov64(Ob.Slot.reg(d), src, o), {==}),
    pure.store_rbp(src, Ob.Spill.slot(ctx, d), o))

def pure.push_with.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, +k: Nat, hf: @+r: U32 -> Pure(o, f(r, o), k)) -> Pure(o, Ob.Push.with.if(in_reg, ctx, d, f, o), Nat.add(k, 15n)):
  match in_reg:
    case True{}:
      pure.weaken(o, f(Ob.Slot.reg(d), o), k, Nat.add(k, 15n), hf(Ob.Slot.reg(d)), (%K.add.zero(k) : Le(_, Nat.add(k, 15n)); K.le.mono(k, 0n, 15n, {==})))
    case False{}:
      +o1 = f(Ob.R.r11(), o)
      pure.then(o, o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), k, 15n, hf(Ob.R.r11()), pure.store_slot(ctx, d, Ob.R.r11(), o1))

def pure.push_with(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, +k: Nat, hf: @+r: U32 -> Pure(o, f(r, o), k)) -> Pure(o, Ob.Push.with(ctx, d, f, o), Nat.add(k, 15n)):
  pure.push_with.if(U32.is_lt(d, 8), ctx, d, f, o, k, hf)

# Higher-level pure emitters (opcodes, calls, prologue, epilogue)
# ---------------------------------------------------------------

def pure.bin64(+op: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.bin64(op, ctx, d, o), 48n):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +o1 = Ob.Load.slot(ctx, b, Ob.R.r11(), o)
  +o2 = Ob.Load.slot(ctx, a, Ob.R.rbx(), o1)
  +o3 = Ob.X.rr64(op, Ob.R.rbx(), Ob.R.r11(), o2)
  pure.if(U32.is_lt(b, 8),
    u => Ob.X.rr64(op, Ob.Slot.reg(a), Ob.Slot.reg(b), u),
    u => Ob.If.out(U32.is_lt(a, 8),
      v => Ob.X.rr64(op, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr64(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)))), u),
    o, 48n,
    pure.weaken(o, Ob.X.rr64(op, Ob.Slot.reg(a), Ob.Slot.reg(b), o), 3n, 48n, pure.rr64(op, Ob.Slot.reg(a), Ob.Slot.reg(b), o), {==}),
    pure.if(U32.is_lt(a, 8),
      v => Ob.X.rr64(op, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr64(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)))),
      o, 48n,
      pure.weaken(o, Ob.X.rr64(op, Ob.Slot.reg(a), Ob.R.r11(), o1), 18n, 48n,
        pure.then(o, o1, Ob.X.rr64(op, Ob.Slot.reg(a), Ob.R.r11(), o1), 15n, 3n, pure.load_slot(ctx, b, Ob.R.r11(), o), pure.rr64(op, Ob.Slot.reg(a), Ob.R.r11(), o1)), {==}),
      pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 15n, 33n, pure.load_slot(ctx, b, Ob.R.r11(), o),
        pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 15n, 18n, pure.load_slot(ctx, a, Ob.R.rbx(), o1),
          pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 3n, 15n, pure.rr64(op, Ob.R.rbx(), Ob.R.r11(), o2), pure.store_slot(ctx, a, Ob.R.rbx(), o3))))))

def pure.bin32(+op: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.bin32(op, ctx, d, o), 48n):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +o1 = Ob.Load.slot(ctx, b, Ob.R.r11(), o)
  +o2 = Ob.Load.slot(ctx, a, Ob.R.rbx(), o1)
  +o3 = Ob.X.rr32(op, Ob.R.rbx(), Ob.R.r11(), o2)
  pure.if(U32.is_lt(b, 8),
    u => Ob.X.rr32(op, Ob.Slot.reg(a), Ob.Slot.reg(b), u),
    u => Ob.If.out(U32.is_lt(a, 8),
      v => Ob.X.rr32(op, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr32(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)))), u),
    o, 48n,
    pure.weaken(o, Ob.X.rr32(op, Ob.Slot.reg(a), Ob.Slot.reg(b), o), 3n, 48n, pure.rr32(op, Ob.Slot.reg(a), Ob.Slot.reg(b), o), {==}),
    pure.if(U32.is_lt(a, 8),
      v => Ob.X.rr32(op, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr32(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)))),
      o, 48n,
      pure.weaken(o, Ob.X.rr32(op, Ob.Slot.reg(a), Ob.R.r11(), o1), 18n, 48n,
        pure.then(o, o1, Ob.X.rr32(op, Ob.Slot.reg(a), Ob.R.r11(), o1), 15n, 3n, pure.load_slot(ctx, b, Ob.R.r11(), o), pure.rr32(op, Ob.Slot.reg(a), Ob.R.r11(), o1)), {==}),
      pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 15n, 33n, pure.load_slot(ctx, b, Ob.R.r11(), o),
        pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 15n, 18n, pure.load_slot(ctx, a, Ob.R.rbx(), o1),
          pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 3n, 15n, pure.rr32(op, Ob.R.rbx(), Ob.R.r11(), o2), pure.store_slot(ctx, a, Ob.R.rbx(), o3))))))

def pure.mul64(+ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.mul64(ctx, d, o), 49n):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +o1 = Ob.Load.slot(ctx, b, Ob.R.r11(), o)
  +o2 = Ob.Load.slot(ctx, a, Ob.R.rbx(), o1)
  +o3 = Ob.X.imul64(Ob.R.rbx(), Ob.R.r11(), o2)
  pure.if(U32.is_lt(b, 8),
    u => Ob.X.imul64(Ob.Slot.reg(a), Ob.Slot.reg(b), u),
    u => Ob.If.out(U32.is_lt(a, 8),
      v => Ob.X.imul64(Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul64(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)))), u),
    o, 49n,
    pure.weaken(o, Ob.X.imul64(Ob.Slot.reg(a), Ob.Slot.reg(b), o), 4n, 49n, pure.imul64(Ob.Slot.reg(a), Ob.Slot.reg(b), o), {==}),
    pure.if(U32.is_lt(a, 8),
      v => Ob.X.imul64(Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul64(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)))),
      o, 49n,
      pure.weaken(o, Ob.X.imul64(Ob.Slot.reg(a), Ob.R.r11(), o1), 19n, 49n,
        pure.then(o, o1, Ob.X.imul64(Ob.Slot.reg(a), Ob.R.r11(), o1), 15n, 4n, pure.load_slot(ctx, b, Ob.R.r11(), o), pure.imul64(Ob.Slot.reg(a), Ob.R.r11(), o1)), {==}),
      pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 15n, 34n, pure.load_slot(ctx, b, Ob.R.r11(), o),
        pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 15n, 19n, pure.load_slot(ctx, a, Ob.R.rbx(), o1),
          pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 4n, 15n, pure.imul64(Ob.R.rbx(), Ob.R.r11(), o2), pure.store_slot(ctx, a, Ob.R.rbx(), o3))))))

def pure.mul32(+ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.mul32(ctx, d, o), 49n):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +o1 = Ob.Load.slot(ctx, b, Ob.R.r11(), o)
  +o2 = Ob.Load.slot(ctx, a, Ob.R.rbx(), o1)
  +o3 = Ob.X.imul32(Ob.R.rbx(), Ob.R.r11(), o2)
  pure.if(U32.is_lt(b, 8),
    u => Ob.X.imul32(Ob.Slot.reg(a), Ob.Slot.reg(b), u),
    u => Ob.If.out(U32.is_lt(a, 8),
      v => Ob.X.imul32(Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul32(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)))), u),
    o, 49n,
    pure.weaken(o, Ob.X.imul32(Ob.Slot.reg(a), Ob.Slot.reg(b), o), 4n, 49n, pure.imul32(Ob.Slot.reg(a), Ob.Slot.reg(b), o), {==}),
    pure.if(U32.is_lt(a, 8),
      v => Ob.X.imul32(Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul32(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v)))),
      o, 49n,
      pure.weaken(o, Ob.X.imul32(Ob.Slot.reg(a), Ob.R.r11(), o1), 19n, 49n,
        pure.then(o, o1, Ob.X.imul32(Ob.Slot.reg(a), Ob.R.r11(), o1), 15n, 4n, pure.load_slot(ctx, b, Ob.R.r11(), o), pure.imul32(Ob.Slot.reg(a), Ob.R.r11(), o1)), {==}),
      pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 15n, 34n, pure.load_slot(ctx, b, Ob.R.r11(), o),
        pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 15n, 19n, pure.load_slot(ctx, a, Ob.R.rbx(), o1),
          pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.rbx(), o3), 4n, 15n, pure.imul32(Ob.R.rbx(), Ob.R.r11(), o2), pure.store_slot(ctx, a, Ob.R.rbx(), o3))))))

def pure.cmp(+cc: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.cmp(cc, ctx, d, o), 56n):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +o0 = Ob.X.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b), o)
  +o1 = Ob.Load.slot(ctx, b, Ob.R.r11(), o)
  +o1c = Ob.X.rr64(57, Ob.Slot.reg(a), Ob.R.r11(), o1)
  +o2 = Ob.Load.slot(ctx, a, Ob.R.rbx(), o1)
  +o3 = Ob.X.rr64(57, Ob.R.rbx(), Ob.R.r11(), o2)
  +o4 = Ob.X.setcc(cc, Ob.R.rbx(), o3)
  pure.if(U32.is_lt(b, 8),
    u => Ob.X.setcc(cc, Ob.Slot.reg(a), Ob.X.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b), u)),
    u => Ob.If.out(U32.is_lt(a, 8),
      v => Ob.X.setcc(cc, Ob.Slot.reg(a), Ob.X.rr64(57, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v))),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(cc, Ob.R.rbx(), Ob.X.rr64(57, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v))))), u),
    o, 56n,
    pure.weaken(o, Ob.X.setcc(cc, Ob.Slot.reg(a), o0), 11n, 56n,
      pure.then(o, o0, Ob.X.setcc(cc, Ob.Slot.reg(a), o0), 3n, 8n, pure.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b), o), pure.setcc(cc, Ob.Slot.reg(a), o0)), {==}),
    pure.if(U32.is_lt(a, 8),
      v => Ob.X.setcc(cc, Ob.Slot.reg(a), Ob.X.rr64(57, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), v))),
      v => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(cc, Ob.R.rbx(), Ob.X.rr64(57, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), v))))),
      o, 56n,
      pure.weaken(o, Ob.X.setcc(cc, Ob.Slot.reg(a), o1c), 26n, 56n,
        pure.then(o, o1, Ob.X.setcc(cc, Ob.Slot.reg(a), o1c), 15n, 11n, pure.load_slot(ctx, b, Ob.R.r11(), o),
          pure.then(o1, o1c, Ob.X.setcc(cc, Ob.Slot.reg(a), o1c), 3n, 8n, pure.rr64(57, Ob.Slot.reg(a), Ob.R.r11(), o1), pure.setcc(cc, Ob.Slot.reg(a), o1c))), {==}),
      pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.rbx(), o4), 15n, 41n, pure.load_slot(ctx, b, Ob.R.r11(), o),
        pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.rbx(), o4), 15n, 26n, pure.load_slot(ctx, a, Ob.R.rbx(), o1),
          pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.rbx(), o4), 3n, 23n, pure.rr64(57, Ob.R.rbx(), Ob.R.r11(), o2),
            pure.then(o3, o4, Ob.Store.slot(ctx, a, Ob.R.rbx(), o4), 8n, 15n, pure.setcc(cc, Ob.R.rbx(), o3), pure.store_slot(ctx, a, Ob.R.rbx(), o4)))))))

def pure.shift(+is64: Bool, +ext: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.shift(is64, ext, ctx, d, o), 54n):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +o1 = Ob.X.mov64(Ob.R.r11(), Ob.R.rcx(), o)
  +o2 = Ob.Load.slot(ctx, a, Ob.R.rbx(), o1)
  +o3 = Ob.Load.slot(ctx, b, Ob.R.rcx(), o2)
  +o4 = Ob.X.shift.sz(is64, ext, Ob.R.rbx(), o3)
  +o5 = Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), o4)
  pure.if(U32.is_eq(d, 2),
    u => Ob.X.shift.sz(is64, ext, Ob.R.rax(), u),
    u => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), Ob.X.shift.sz(is64, ext, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rcx(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.r11(), Ob.R.rcx(), u)))))),
    o, 54n,
    pure.weaken(o, Ob.X.shift.sz(is64, ext, Ob.R.rax(), o), 3n, 54n, pure.shift_sz(is64, ext, Ob.R.rax(), o), {==}),
    pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.rbx(), o5), 3n, 51n, pure.mov64(Ob.R.r11(), Ob.R.rcx(), o),
      pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.rbx(), o5), 15n, 36n, pure.load_slot(ctx, a, Ob.R.rbx(), o1),
        pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.rbx(), o5), 15n, 21n, pure.load_slot(ctx, b, Ob.R.rcx(), o2),
          pure.then(o3, o4, Ob.Store.slot(ctx, a, Ob.R.rbx(), o5), 3n, 18n, pure.shift_sz(is64, ext, Ob.R.rbx(), o3),
            pure.then(o4, o5, Ob.Store.slot(ctx, a, Ob.R.rbx(), o5), 3n, 15n, pure.mov64(Ob.R.rcx(), Ob.R.r11(), o4), pure.store_slot(ctx, a, Ob.R.rbx(), o5)))))))

def pure.div.fast(+is_rem: Bool, +o: Ob.Out) -> Pure(o, Ob.Emit.div.fast(is_rem, o), 16n):
  +o1 = Ob.X.rr64(133, Ob.R.rcx(), Ob.R.rcx(), o)
  +o2 = Ob.Out.bytes([117, 2, 15, 11], o1)
  +o3 = Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), o2)
  +o4 = Ob.X.div64(Ob.R.rcx(), o3)
  +o5 = Ob.If.out(is_rem, u => Ob.X.mov64(Ob.R.rax(), Ob.R.rdx(), u), u => u, o4)
  pure.then(o, o1, o5, 3n, 13n, pure.rr64(133, Ob.R.rcx(), Ob.R.rcx(), o),
    pure.then(o1, o2, o5, 4n, 9n, pure.bytes([117, 2, 15, 11], o1),
      pure.then(o2, o3, o5, 3n, 6n, pure.rr32(49, Ob.R.rdx(), Ob.R.rdx(), o2),
        pure.then(o3, o4, o5, 3n, 3n, pure.div64(Ob.R.rcx(), o3),
          pure.if(is_rem, u => Ob.X.mov64(Ob.R.rax(), Ob.R.rdx(), u), u => u, o4, 3n, pure.mov64(Ob.R.rax(), Ob.R.rdx(), o4), pure.weaken(o4, o4, 0n, 3n, pure.id(o4), {==}))))))

def pure.div.slow(+is_rem: Bool, +ctx: Ob.Ctx, +a: U32, +b: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.div.slow(is_rem, ctx, a, b, o), 72n):
  +s1 = Ob.X.push(Ob.R.rax(), o)
  +s2 = Ob.X.push(Ob.R.rdx(), s1)
  +s3 = Ob.Load.slot(ctx, b, Ob.R.r11(), s2)
  +o1 = Ob.Load.slot(ctx, a, Ob.R.rbx(), s3)
  +t1 = Ob.X.rr64(133, Ob.R.r11(), Ob.R.r11(), o1)
  +t2 = Ob.Out.bytes([117, 2, 15, 11], t1)
  +t3 = Ob.X.mov64(Ob.R.rax(), Ob.R.rbx(), t2)
  +t4 = Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), t3)
  +o2 = Ob.X.div64(Ob.R.r11(), t4)
  +u1 = Ob.If.out(is_rem, w => Ob.X.mov64(Ob.R.rbx(), Ob.R.rdx(), w), w => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), w), o2)
  +u2 = Ob.X.pop(Ob.R.rdx(), u1)
  +u3 = Ob.X.pop(Ob.R.rax(), u2)
  +u4 = Ob.Store.slot(ctx, a, Ob.R.rbx(), u3)
  pure.then(o, o1, u4, 34n, 38n,
    pure.then(o, s1, o1, 2n, 32n, pure.push(Ob.R.rax(), o),
      pure.then(s1, s2, o1, 2n, 30n, pure.push(Ob.R.rdx(), s1),
        pure.then(s2, s3, o1, 15n, 15n, pure.load_slot(ctx, b, Ob.R.r11(), s2), pure.load_slot(ctx, a, Ob.R.rbx(), s3)))),
    pure.then(o1, o2, u4, 16n, 22n,
      pure.then(o1, t1, o2, 3n, 13n, pure.rr64(133, Ob.R.r11(), Ob.R.r11(), o1),
        pure.then(t1, t2, o2, 4n, 9n, pure.bytes([117, 2, 15, 11], t1),
          pure.then(t2, t3, o2, 3n, 6n, pure.mov64(Ob.R.rax(), Ob.R.rbx(), t2),
            pure.then(t3, t4, o2, 3n, 3n, pure.rr32(49, Ob.R.rdx(), Ob.R.rdx(), t3), pure.div64(Ob.R.r11(), t4))))),
      pure.then(o2, u1, u4, 3n, 19n,
        pure.if(is_rem, w => Ob.X.mov64(Ob.R.rbx(), Ob.R.rdx(), w), w => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), w), o2, 3n,
          pure.mov64(Ob.R.rbx(), Ob.R.rdx(), o2), pure.mov64(Ob.R.rbx(), Ob.R.rax(), o2)),
        pure.then(u1, u2, u4, 2n, 17n, pure.pop(Ob.R.rdx(), u1),
          pure.then(u2, u3, u4, 2n, 15n, pure.pop(Ob.R.rax(), u2), pure.store_slot(ctx, a, Ob.R.rbx(), u3))))))

def pure.div(+is_rem: Bool, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.div(is_rem, ctx, d, o), 72n):
  pure.if(U32.is_eq(d, 2), u => Ob.Emit.div.fast(is_rem, u), u => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), u), o, 72n,
    pure.weaken(o, Ob.Emit.div.fast(is_rem, o), 16n, 72n, pure.div.fast(is_rem, o), {==}),
    pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o))

def pure.select(+ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.select(ctx, d, o), 67n):
  +x = U32.sub(d, 3)
  +y = U32.sub(d, 2)
  +c = U32.sub(d, 1)
  +f1 = Ob.X.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c), o)
  +s1 = Ob.Load.slot(ctx, c, Ob.R.r11(), o)
  +s2 = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), s1)
  +s3 = Ob.Load.slot(ctx, y, Ob.R.r11(), s2)
  +s4 = Ob.Load.slot(ctx, x, Ob.R.rbx(), s3)
  +s5 = Ob.X.cmove(Ob.R.rbx(), Ob.R.r11(), s4)
  +s6 = Ob.Store.slot(ctx, x, Ob.R.rbx(), s5)
  pure.if(U32.is_lt(c, 8),
    u => Ob.X.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y), Ob.X.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c), u)),
    u => Ob.Store.slot(ctx, x, Ob.R.rbx(), Ob.X.cmove(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, x, Ob.R.rbx(), Ob.Load.slot(ctx, y, Ob.R.r11(), Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, c, Ob.R.r11(), u)))))),
    o, 67n,
    pure.weaken(o, Ob.X.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y), f1), 7n, 67n,
      pure.then(o, f1, Ob.X.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y), f1), 3n, 4n, pure.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c), o), pure.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y), f1)), {==}),
    pure.then(o, s1, s6, 15n, 52n, pure.load_slot(ctx, c, Ob.R.r11(), o),
      pure.then(s1, s2, s6, 3n, 49n, pure.rr32(133, Ob.R.r11(), Ob.R.r11(), s1),
        pure.then(s2, s3, s6, 15n, 34n, pure.load_slot(ctx, y, Ob.R.r11(), s2),
          pure.then(s3, s4, s6, 15n, 19n, pure.load_slot(ctx, x, Ob.R.rbx(), s3),
            pure.then(s4, s5, s6, 4n, 15n, pure.cmove(Ob.R.rbx(), Ob.R.r11(), s4), pure.store_slot(ctx, x, Ob.R.rbx(), s5)))))))

def pure.test_sz(+is64: Bool, +r: U32, +o: Ob.Out) -> Pure(o, Ob.X.test.sz(is64, r, o), 3n):
  pure.if(is64, u => Ob.X.rr64(133, r, r, u), u => Ob.X.rr32(133, r, r, u), o, 3n, pure.rr64(133, r, r, o), pure.rr32(133, r, r, o))

def pure.eqz(+is64: Bool, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.eqz(is64, ctx, d, o), 41n):
  +a = U32.sub(d, 1)
  +f1 = Ob.X.test.sz(is64, Ob.Slot.reg(a), o)
  +s1 = Ob.Load.slot(ctx, a, Ob.R.rbx(), o)
  +s2 = Ob.X.test.sz(is64, Ob.R.rbx(), s1)
  +s3 = Ob.X.setcc(148, Ob.R.rbx(), s2)
  +s4 = Ob.Store.slot(ctx, a, Ob.R.rbx(), s3)
  pure.if(U32.is_lt(a, 8),
    u => Ob.X.setcc(148, Ob.Slot.reg(a), Ob.X.test.sz(is64, Ob.Slot.reg(a), u)),
    u => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(148, Ob.R.rbx(), Ob.X.test.sz(is64, Ob.R.rbx(), Ob.Load.slot(ctx, a, Ob.R.rbx(), u)))),
    o, 41n,
    pure.weaken(o, Ob.X.setcc(148, Ob.Slot.reg(a), f1), 11n, 41n,
      pure.then(o, f1, Ob.X.setcc(148, Ob.Slot.reg(a), f1), 3n, 8n, pure.test_sz(is64, Ob.Slot.reg(a), o), pure.setcc(148, Ob.Slot.reg(a), f1)), {==}),
    pure.then(o, s1, s4, 15n, 26n, pure.load_slot(ctx, a, Ob.R.rbx(), o),
      pure.then(s1, s2, s4, 3n, 23n, pure.test_sz(is64, Ob.R.rbx(), s1),
        pure.then(s2, s3, s4, 8n, 15n, pure.setcc(148, Ob.R.rbx(), s2), pure.store_slot(ctx, a, Ob.R.rbx(), s3)))))

def pure.wrap(+ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.wrap(ctx, d, o), 33n):
  +a = U32.sub(d, 1)
  +s1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
  +s2 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), s1)
  pure.if(U32.is_lt(a, 8),
    u => Ob.X.mov32(Ob.Slot.reg(a), Ob.Slot.reg(a), u),
    u => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), u))),
    o, 33n,
    pure.weaken(o, Ob.X.mov32(Ob.Slot.reg(a), Ob.Slot.reg(a), o), 3n, 33n, pure.mov32(Ob.Slot.reg(a), Ob.Slot.reg(a), o), {==}),
    pure.then(o, s1, Ob.Store.slot(ctx, a, Ob.R.r11(), s2), 15n, 18n, pure.load_slot(ctx, a, Ob.R.r11(), o),
      pure.then(s1, s2, Ob.Store.slot(ctx, a, Ob.R.r11(), s2), 3n, 15n, pure.mov32(Ob.R.r11(), Ob.R.r11(), s1), pure.store_slot(ctx, a, Ob.R.r11(), s2))))

def pure.extend_s(+ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.extend_s(ctx, d, o), 33n):
  +a = U32.sub(d, 1)
  +s1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
  +s2 = Ob.X.movsxd(Ob.R.r11(), Ob.R.r11(), s1)
  pure.if(U32.is_lt(a, 8),
    u => Ob.X.movsxd(Ob.Slot.reg(a), Ob.Slot.reg(a), u),
    u => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.movsxd(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), u))),
    o, 33n,
    pure.weaken(o, Ob.X.movsxd(Ob.Slot.reg(a), Ob.Slot.reg(a), o), 3n, 33n, pure.movsxd(Ob.Slot.reg(a), Ob.Slot.reg(a), o), {==}),
    pure.then(o, s1, Ob.Store.slot(ctx, a, Ob.R.r11(), s2), 15n, 18n, pure.load_slot(ctx, a, Ob.R.r11(), o),
      pure.then(s1, s2, Ob.Store.slot(ctx, a, Ob.R.r11(), s2), 3n, 15n, pure.movsxd(Ob.R.r11(), Ob.R.r11(), s1), pure.store_slot(ctx, a, Ob.R.r11(), s2))))

def pure.mask(m: Em.Mask, +dst: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.mask(m, dst, o), 10n):
  match m:
    case Em.Mask.none{}:
      pure.imm64(dst, 4294967295, 4294967295, o)
    case Em.Mask.aligned{}:
      pure.imm64(dst, 4294967288, 4294967295, o)
    case Em.Mask.high{}:
      pure.imm64(dst, 0, 4294967295, o)
    case Em.Mask.no_data{}:
      pure.imm64(dst, 0, 4294967279, o)

def pure.op(op: Em.Opcode, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.op(op, ctx, d, o), 72n):
  match op:
    case Em.Opcode.unreachable{}:
      pure.weaken(o, Ob.X.ud2(o), 2n, 72n, pure.bytes([15, 11], o), {==})
    case Em.Opcode.return{}:
      +o1 = Ob.Load.slot(ctx, U32.sub(d, 1), Ob.R.rax(), o)
      pure.weaken(o, Ob.X.epilogue(o1), 20n, 72n,
        pure.then(o, o1, Ob.X.epilogue(o1), 15n, 5n, pure.load_slot(ctx, U32.sub(d, 1), Ob.R.rax(), o), pure.bytes([72, 137, 236, 93, 195], o1)), {==})
    case Em.Opcode.select{}:
      pure.weaken(o, Ob.Emit.select(ctx, d, o), 67n, 72n, pure.select(ctx, d, o), {==})
    case Em.Opcode.add{}:
      pure.weaken(o, Ob.Emit.bin64(1, ctx, d, o), 48n, 72n, pure.bin64(1, ctx, d, o), {==})
    case Em.Opcode.sub{}:
      pure.weaken(o, Ob.Emit.bin64(41, ctx, d, o), 48n, 72n, pure.bin64(41, ctx, d, o), {==})
    case Em.Opcode.mul{}:
      pure.weaken(o, Ob.Emit.mul64(ctx, d, o), 49n, 72n, pure.mul64(ctx, d, o), {==})
    case Em.Opcode.div{}:
      pure.div(False{}, ctx, d, o)
    case Em.Opcode.rem{}:
      pure.div(True{}, ctx, d, o)
    case Em.Opcode.and{}:
      pure.weaken(o, Ob.Emit.bin64(33, ctx, d, o), 48n, 72n, pure.bin64(33, ctx, d, o), {==})
    case Em.Opcode.or{}:
      pure.weaken(o, Ob.Emit.bin64(9, ctx, d, o), 48n, 72n, pure.bin64(9, ctx, d, o), {==})
    case Em.Opcode.xor{}:
      pure.weaken(o, Ob.Emit.bin64(49, ctx, d, o), 48n, 72n, pure.bin64(49, ctx, d, o), {==})
    case Em.Opcode.shl{}:
      pure.weaken(o, Ob.Emit.shift(True{}, 4, ctx, d, o), 54n, 72n, pure.shift(True{}, 4, ctx, d, o), {==})
    case Em.Opcode.shr{}:
      pure.weaken(o, Ob.Emit.shift(True{}, 5, ctx, d, o), 54n, 72n, pure.shift(True{}, 5, ctx, d, o), {==})
    case Em.Opcode.eq{}:
      pure.weaken(o, Ob.Emit.cmp(148, ctx, d, o), 56n, 72n, pure.cmp(148, ctx, d, o), {==})
    case Em.Opcode.lt{}:
      pure.weaken(o, Ob.Emit.cmp(146, ctx, d, o), 56n, 72n, pure.cmp(146, ctx, d, o), {==})
    case Em.Opcode.ge{}:
      pure.weaken(o, Ob.Emit.cmp(147, ctx, d, o), 56n, 72n, pure.cmp(147, ctx, d, o), {==})
    case Em.Opcode.ge_s{}:
      pure.weaken(o, Ob.Emit.cmp(157, ctx, d, o), 56n, 72n, pure.cmp(157, ctx, d, o), {==})
    case Em.Opcode.eqz{}:
      pure.weaken(o, Ob.Emit.eqz(True{}, ctx, d, o), 41n, 72n, pure.eqz(True{}, ctx, d, o), {==})
    case Em.Opcode.add32{}:
      pure.weaken(o, Ob.Emit.bin32(1, ctx, d, o), 48n, 72n, pure.bin32(1, ctx, d, o), {==})
    case Em.Opcode.sub32{}:
      pure.weaken(o, Ob.Emit.bin32(41, ctx, d, o), 48n, 72n, pure.bin32(41, ctx, d, o), {==})
    case Em.Opcode.mul32{}:
      pure.weaken(o, Ob.Emit.mul32(ctx, d, o), 49n, 72n, pure.mul32(ctx, d, o), {==})
    case Em.Opcode.and32{}:
      pure.weaken(o, Ob.Emit.bin32(33, ctx, d, o), 48n, 72n, pure.bin32(33, ctx, d, o), {==})
    case Em.Opcode.or32{}:
      pure.weaken(o, Ob.Emit.bin32(9, ctx, d, o), 48n, 72n, pure.bin32(9, ctx, d, o), {==})
    case Em.Opcode.shl32{}:
      pure.weaken(o, Ob.Emit.shift(False{}, 4, ctx, d, o), 54n, 72n, pure.shift(False{}, 4, ctx, d, o), {==})
    case Em.Opcode.shr32{}:
      pure.weaken(o, Ob.Emit.shift(False{}, 5, ctx, d, o), 54n, 72n, pure.shift(False{}, 5, ctx, d, o), {==})
    case Em.Opcode.eqz32{}:
      pure.weaken(o, Ob.Emit.eqz(False{}, ctx, d, o), 41n, 72n, pure.eqz(False{}, ctx, d, o), {==})
    case Em.Opcode.wrap{}:
      pure.weaken(o, Ob.Emit.wrap(ctx, d, o), 33n, 72n, pure.wrap(ctx, d, o), {==})
    case Em.Opcode.extend{}:
      pure.weaken(o, Ob.Emit.wrap(ctx, d, o), 33n, 72n, pure.wrap(ctx, d, o), {==})
    case Em.Opcode.extend_s{}:
      pure.weaken(o, Ob.Emit.extend_s(ctx, d, o), 33n, 72n, pure.extend_s(ctx, d, o), {==})

def pure.store_local(+ctx: Ob.Ctx, +a: U32, +i: U32, +o: Ob.Out) -> Pure(o, Ob.Store.local(ctx, a, i, o), 30n):
  +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
  pure.if(U32.is_lt(a, 8),
    u => Ob.X.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i), u),
    u => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), Ob.Load.slot(ctx, a, Ob.R.r11(), u)),
    o, 30n,
    pure.weaken(o, Ob.X.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i), o), 15n, 30n, pure.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i), o), {==}),
    pure.then(o, o1, Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), o1), 15n, 15n, pure.load_slot(ctx, a, Ob.R.r11(), o), pure.store_rbp(Ob.R.r11(), Ob.Local.slot(i), o1)))

def pure.store_reg(+ctx: Ob.Ctx, +a: U32, +i: U32, +o: Ob.Out) -> Pure(o, Ob.Store.reg(ctx, a, i, o), 22n):
  +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
  pure.if(U32.is_lt(a, 8),
    u => Ob.X.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.Slot.reg(a), u),
    u => Ob.X.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), u)),
    o, 22n,
    pure.weaken(o, Ob.X.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.Slot.reg(a), o), 7n, 22n, pure.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.Slot.reg(a), o), {==}),
    pure.then(o, o1, Ob.X.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.R.r11(), o1), 15n, 7n, pure.load_slot(ctx, a, Ob.R.r11(), o), pure.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.R.r11(), o1)))

# Loop helpers for calls, jumps, goto, and prologue
# -------------------------------------------------

def mul.succ(c: Nat, +n: Nat) -> {Nat.mul(c, 1n+n) == Nat.add(c, Nat.mul(c, n)) : Nat}:
  match c:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, Nat.mul(p, 1n+n)), Nat.add(p, Nat.add(n, Nat.mul(p, n))),
        Equal.trans(Nat, Nat.add(n, Nat.mul(p, 1n+n)), Nat.add(n, Nat.add(p, Nat.mul(p, n))), Nat.add(p, Nat.add(n, Nat.mul(p, n))),
          Equal.cong(Nat, Nat, x => Nat.add(n, x), Nat.mul(p, 1n+n), Nat.add(p, Nat.mul(p, n)), mul.succ(p, n)),
          K.add.swap(p, n, Nat.mul(p, n))))

def pure.lea_rbp_rcx(+slot: U32, +o: Ob.Out) -> Pure(o, Ob.Lea.rbp.rcx(slot, o), 16n):
  +a1 = Ob.Out.bytes([72, 141, 141], o)
  +b1 = Ob.X.imm64(Ob.R.r11(), Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o)
  +b2 = Ob.X.mov64(Ob.R.rcx(), Ob.R.rbp(), b1)
  pure.if(U32.is_lt(slot, 268435456),
    o1 => Ob.Out.u32(Ob.Neg8.lo(slot), Ob.Out.bytes([72, 141, 141], o1)),
    o1 => Ob.X.rr64(1, Ob.R.rcx(), Ob.R.r11(), Ob.X.mov64(Ob.R.rcx(), Ob.R.rbp(), Ob.X.imm64(Ob.R.r11(), Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o1))),
    o, 16n,
    pure.weaken(o, Ob.Out.u32(Ob.Neg8.lo(slot), a1), 7n, 16n,
      pure.then(o, a1, Ob.Out.u32(Ob.Neg8.lo(slot), a1), 3n, 4n, pure.bytes([72, 141, 141], o), pure.u32(Ob.Neg8.lo(slot), a1)), {==}),
    pure.then(o, b1, Ob.X.rr64(1, Ob.R.rcx(), Ob.R.r11(), b2), 10n, 6n, pure.imm64(Ob.R.r11(), Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o),
      pure.then(b1, b2, Ob.X.rr64(1, Ob.R.rcx(), Ob.R.r11(), b2), 3n, 3n, pure.mov64(Ob.R.rcx(), Ob.R.rbp(), b1), pure.rr64(1, Ob.R.rcx(), Ob.R.r11(), b2))))

def pure.copy_args_over(+k: U32, +base: U32, +ctx: Ob.Ctx, +o: Ob.Out) -> Pure(o, Ob.Copy.args.over(k, base, ctx, o), 53n):
  +o1 = Ob.Out.bytes([81, 82], o)
  +o2 = Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), o1)
  +o3 = Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187], o2)
  +o4 = Ob.Out.u32(U32.sub(k, 8), o3)
  +o5 = Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89], o4)
  pure.if(U32.is_lt(8, k),
    u => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89],
      Ob.Out.u32(U32.sub(k, 8), Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187],
        Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), Ob.Out.bytes([81, 82], u))))),
    u => u, o, 53n,
    pure.then(o, o1, o5, 2n, 51n, pure.bytes([81, 82], o),
      pure.then(o1, o2, o5, 16n, 35n, pure.lea_rbp_rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), o1),
        pure.then(o2, o3, o5, 9n, 26n, pure.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187], o2),
          pure.then(o3, o4, o5, 4n, 22n, pure.u32(U32.sub(k, 8), o3),
            pure.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89], o4))))),
    pure.weaken(o, o, 0n, 53n, pure.id(o), {==}))

def pure.shift_args(n: Nat, +i: U32, +base: U32, +ctx: Ob.Ctx, +o: Ob.Out) -> Pure(o, Ob.Shift.args(n, i, base, ctx, o), Nat.mul(15n, n)):
  match n:
    case 0n:
      pure.id(o)
    case 1n++p:
      +o1 = Ob.Load.slot(ctx, U32.add(base, i), Ob.Slot.reg(i), o)
      +res = Ob.Shift.args(p, U32.inc(i), base, ctx, o1)
      %Equal.sym(Nat, Nat.mul(15n, 1n+p), Nat.add(15n, Nat.mul(15n, p)), mul.succ(15n, p)) : Pure(o, res, _)
      pure.then(o, o1, res, 15n, Nat.mul(15n, p), pure.load_slot(ctx, U32.add(base, i), Ob.Slot.reg(i), o), pure.shift_args(p, U32.inc(i), base, ctx, o1))

def min.le.if(c: Bool, +a: U32, +b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == c : Bool}) -> Le(U32.to_nat(Bool.pick(U32, c, a, b)), U32.to_nat(b)):
  match c:
    case True{}:
      K.le.trans(U32.to_nat(a), 1n+U32.to_nat(a), U32.to_nat(b), K.le.succ(U32.to_nat(a), U32.to_nat(a), K.le.refl(U32.to_nat(a))), K.lt.le(U32.to_nat(a), U32.to_nat(b), h))
    case False{}:
      K.le.refl(U32.to_nat(b))

def u32.min.le(a: U32, b: U32) -> Le(U32.to_nat(U32.min(a, b)), U32.to_nat(b)):
  match a b:
    case U32{+x} U32{+y}:
      min.le.if(U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y}, Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), T.lt.to(U32{x}, U32{y})))

def pure.save_regs(n: Nat, +i: U32, +o: Ob.Out) -> Pure(o, Ob.Save.regs(n, i, o), Nat.mul(2n, n)):
  match n:
    case 0n:
      pure.id(o)
    case 1n++p:
      +o1 = Ob.X.push(Ob.Slot.reg(i), o)
      +res = Ob.Save.regs(p, U32.inc(i), o1)
      %Equal.sym(Nat, Nat.mul(2n, 1n+p), Nat.add(2n, Nat.mul(2n, p)), mul.succ(2n, p)) : Pure(o, res, _)
      pure.then(o, o1, res, 2n, Nat.mul(2n, p), pure.push(Ob.Slot.reg(i), o), pure.save_regs(p, U32.inc(i), o1))

def pure.restore_regs(n: Nat, +i: U32, +o: Ob.Out) -> Pure(o, Ob.Restore.regs(n, i, o), Nat.mul(2n, n)):
  match n:
    case 0n:
      pure.id(o)
    case 1n++p:
      +j = U32.sub(i, 1)
      +o1 = Ob.X.pop(Ob.Slot.reg(j), o)
      +res = Ob.Restore.regs(p, j, o1)
      %Equal.sym(Nat, Nat.mul(2n, 1n+p), Nat.add(2n, Nat.mul(2n, p)), mul.succ(2n, p)) : Pure(o, res, _)
      pure.then(o, o1, res, 2n, Nat.mul(2n, p), pure.pop(Ob.Slot.reg(j), o), pure.restore_regs(p, j, o1))

def pure.pad_push(+odd: Bool, +o: Ob.Out) -> Pure(o, Ob.Pad.push(odd, o), 4n):
  pure.if(odd, u => Ob.Out.bytes([72, 131, 236, 8], u), u => u, o, 4n, pure.bytes([72, 131, 236, 8], o), pure.weaken(o, o, 0n, 4n, pure.id(o), {==}))

def pure.pad_pop(+odd: Bool, +o: Ob.Out) -> Pure(o, Ob.Pad.pop(odd, o), 4n):
  pure.if(odd, u => Ob.Out.bytes([72, 131, 196, 8], u), u => u, o, 4n, pure.bytes([72, 131, 196, 8], o), pure.weaken(o, o, 0n, 4n, pure.id(o), {==}))

def mul.mono(c: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(c, a), Nat.mul(c, b)):
  match c:
    case 0n:
      {==}
    case 1n++p:
      le.two(a, b, Nat.mul(p, a), Nat.mul(p, b), h, mul.mono(p, a, b, h))

def pure.shift_if(+base: U32, +k: U32, +ctx: Ob.Ctx, +o: Ob.Out) -> Pure(o, Ob.Shift.if(base, k, ctx, o), 120n):
  +m = U32.to_nat(U32.min(k, 8))
  pure.if(U32.is_zero(base), u => u, u => Ob.Shift.args(m, 0, base, ctx, u), o, 120n,
    pure.weaken(o, o, 0n, 120n, pure.id(o), {==}),
    pure.weaken(o, Ob.Shift.args(m, 0, base, ctx, o), Nat.mul(15n, m), 120n, pure.shift_args(m, 0, base, ctx, o), mul.mono(15n, m, 8n, u32.min.le(k, 8))))

def pure.call.slow(+u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx, +o: Ob.Out) -> Pure(o, Ob.Emit.call.slow(u, k, base, ctx, o), 245n):
  +save_n = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(save_n, 1), 1)
  +m = U32.to_nat(U32.min(k, 8))
  +o1 = Ob.Save.regs(U32.to_nat(save_n), 0, o)
  +o2 = Ob.Pad.push(odd, o1)
  +o3 = Ob.Copy.args.over(k, base, ctx, o2)
  +o4 = Ob.Shift.args(m, 0, base, ctx, o3)
  +o5 = Ob.X.imm32(Ob.R.r11(), u, o4)
  +o6 = Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o5)
  +o7 = Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o6)
  +o8 = Ob.Pad.pop(odd, o7)
  +o9 = Ob.Restore.regs(U32.to_nat(save_n), save_n, o8)
  +o10 = Ob.Store.slot(ctx, base, Ob.R.rbx(), o9)
  p_save = pure.weaken(o, o1, Nat.mul(2n, U32.to_nat(save_n)), 16n, pure.save_regs(U32.to_nat(save_n), 0, o), mul.mono(2n, U32.to_nat(save_n), 8n, u32.min.le(base, 8)))
  p_rest = pure.weaken(o8, o9, Nat.mul(2n, U32.to_nat(save_n)), 16n, pure.restore_regs(U32.to_nat(save_n), save_n, o8), mul.mono(2n, U32.to_nat(save_n), 8n, u32.min.le(base, 8)))
  p_sh = pure.weaken(o3, o4, Nat.mul(15n, m), 120n, pure.shift_args(m, 0, base, ctx, o3), mul.mono(15n, m, 8n, u32.min.le(k, 8)))
  p_tail = pure.then(o4, o5, o10, 6n, 46n, pure.imm32(Ob.R.r11(), u, o4),
    pure.then(o5, o6, o10, 8n, 38n, pure.bytes([73, 193, 227, 4, 67, 255, 20, 30], o5),
      pure.then(o6, o7, o10, 3n, 35n, pure.mov64(Ob.R.rbx(), Ob.R.rax(), o6),
        pure.then(o7, o8, o10, 4n, 31n, pure.pad_pop(odd, o7),
          pure.then(o8, o9, o10, 16n, 15n, p_rest, pure.store_slot(ctx, base, Ob.R.rbx(), o9))))))
  pure.then(o, o1, o10, 16n, 229n, p_save,
    pure.then(o1, o2, o10, 4n, 225n, pure.pad_push(odd, o1),
      pure.then(o2, o3, o10, 53n, 172n, pure.copy_args_over(k, base, ctx, o2),
        pure.then(o3, o4, o10, 120n, 52n, p_sh, p_tail))))

def pure.call(+u: U32, +k: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.call(u, k, ctx, d, o), 245n):
  +base = U32.sub(d, k)
  +o1 = Ob.Copy.args.over(k, 0, ctx, o)
  +o2 = Ob.X.imm32(Ob.R.r11(), u, o1)
  +o3 = Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o2)
  p_fast = pure.then(o, o1, o3, 53n, 14n, pure.copy_args_over(k, 0, ctx, o),
    pure.then(o1, o2, o3, 6n, 8n, pure.imm32(Ob.R.r11(), u, o1), pure.bytes([73, 193, 227, 4, 67, 255, 20, 30], o2)))
  pure.if(U32.is_zero(base),
    w => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, w))),
    w => Ob.Emit.call.slow(u, k, base, ctx, w),
    o, 245n,
    pure.weaken(o, o3, 67n, 245n, p_fast, {==}),
    pure.call.slow(u, k, base, ctx, o))

def pure.goto(+t: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.goto(t, ctx, d, o), 224n):
  +k = U32.sub(t, 2)
  +base = U32.sub(U32.sub(d, 1), k)
  +o1 = Ob.Copy.args.over(k, base, ctx, o)
  +o2 = Ob.Load.slot(ctx, U32.sub(d, 1), Ob.R.r11(), o1)
  +o3 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o2)
  +o4 = Ob.Shift.if(base, k, ctx, o3)
  +o5 = Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], o4)
  +o6 = Ob.Out.u32(t, o5)
  +o7 = Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], o6)
  pure.then(o, o1, o7, 53n, 171n, pure.copy_args_over(k, base, ctx, o),
    pure.then(o1, o2, o7, 15n, 156n, pure.load_slot(ctx, U32.sub(d, 1), Ob.R.r11(), o1),
      pure.then(o2, o3, o7, 3n, 153n, pure.mov32(Ob.R.r11(), Ob.R.r11(), o2),
        pure.then(o3, o4, o7, 120n, 33n, pure.shift_if(base, k, ctx, o3),
          pure.then(o4, o5, o7, 17n, 16n, pure.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], o4),
            pure.then(o5, o6, o7, 4n, 12n, pure.u32(t, o5), pure.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], o6)))))))

def pure.prologue_regs(n: Nat, +i: U32, +o: Ob.Out) -> Pure(o, Ob.Prologue.regs(n, i, o), Nat.mul(7n, n)):
  match n:
    case 0n:
      pure.id(o)
    case 1n++q:
      +o1 = Ob.X.store_base(Ob.R.rbp(), Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i), o)
      +res = Ob.Prologue.regs(q, U32.inc(i), o1)
      %Equal.sym(Nat, Nat.mul(7n, 1n+q), Nat.add(7n, Nat.mul(7n, q)), mul.succ(7n, q)) : Pure(o, res, _)
      pure.then(o, o1, res, 7n, Nat.mul(7n, q), pure.store_base(Ob.R.rbp(), Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i), o), pure.prologue_regs(q, U32.inc(i), o1))

def pure.prologue_over(+p: U32, +o: Ob.Out) -> Pure(o, Ob.Prologue.over(p, o), 37n):
  +o1 = Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o)
  +o2 = Ob.Out.u32(U32.sub(p, 8), o1)
  +o3 = Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o2)
  pure.if(U32.is_lt(8, p),
    u => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
      Ob.Out.u32(U32.sub(p, 8), Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], u))),
    u => u, o, 37n,
    pure.then(o, o1, o3, 13n, 24n, pure.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o),
      pure.then(o1, o2, o3, 4n, 20n, pure.u32(U32.sub(p, 8), o1),
        pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o2))),
    pure.weaken(o, o, 0n, 37n, pure.id(o), {==}))

def pure.frame_sub(+slots: U32, +o: Ob.Out) -> Pure(o, Ob.Frame.sub(slots, o), 13n):
  +a1 = Ob.Out.bytes([72, 129, 236], o)
  +b1 = Ob.X.imm64(Ob.R.r11(), U32.shln(slots, 3n), U32.shrn(slots, 29n), o)
  pure.if(U32.is_lt(slots, 268435456),
    o1 => Ob.Out.u32(U32.shln(slots, 3n), Ob.Out.bytes([72, 129, 236], o1)),
    o1 => Ob.Out.bytes([76, 41, 220], Ob.X.imm64(Ob.R.r11(), U32.shln(slots, 3n), U32.shrn(slots, 29n), o1)),
    o, 13n,
    pure.weaken(o, Ob.Out.u32(U32.shln(slots, 3n), a1), 7n, 13n,
      pure.then(o, a1, Ob.Out.u32(U32.shln(slots, 3n), a1), 3n, 4n, pure.bytes([72, 129, 236], o), pure.u32(U32.shln(slots, 3n), a1)), {==}),
    pure.then(o, b1, Ob.Out.bytes([76, 41, 220], b1), 10n, 3n, pure.imm64(Ob.R.r11(), U32.shln(slots, 3n), U32.shrn(slots, 29n), o), pure.bytes([76, 41, 220], b1)))

def pure.prologue(+p: U32, +ctx: Ob.Ctx, +o: Ob.Out) -> Pure(o, Ob.Out.prologue(p, ctx, o), 110n):
  +m = U32.to_nat(U32.min(p, 8))
  +o1 = Ob.Out.bytes([85, 72, 137, 229], o)
  +o2 = Ob.Frame.sub(Ob.Frame.slots(ctx), o1)
  +o3 = Ob.Prologue.regs(m, 0, o2)
  pure.then(o, o2, Ob.Out.prologue(p, ctx, o), 17n, 93n,
    pure.then(o, o1, o2, 4n, 13n, pure.bytes([85, 72, 137, 229], o), pure.frame_sub(Ob.Frame.slots(ctx), o1)),
    pure.then(o2, o3, Ob.Out.prologue(p, ctx, o), 56n, 37n,
      pure.weaken(o2, o3, Nat.mul(7n, m), 56n, pure.prologue_regs(m, 0, o2), mul.mono(7n, m, 8n, u32.min.le(p, 8))),
      pure.prologue_over(p, o3)))

def pure.epilogue(+o: Ob.Out) -> Pure(o, Ob.X.epilogue(o), 5n):
  pure.bytes([72, 137, 236, 93, 195], o)

def pure.load8_r11(+o: Ob.Out) -> Pure(o, Ob.X.load8_r11(o), 5n):
  pure.bytes([79, 15, 182, 28, 28], o)

def pure.store8_r11_bl(+o: Ob.Out) -> Pure(o, Ob.X.store8_r11_bl(o), 4n):
  pure.bytes([67, 136, 28, 28], o)

def pure.jmp(+off: Nat, +o: Ob.Out) -> Pure(o, Ob.Out.jmp(off, o), 23n):
  +a1 = Ob.Out.byte(233, o)
  +b1 = Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o)
  +b2 = Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), b1)
  pure.if(Ob.Jmp.short(off),
    o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)),
    o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))),
    o, 23n,
    pure.weaken(o, Ob.Out.u32(U32.from_nat(off), a1), 5n, 23n,
      pure.then(o, a1, Ob.Out.u32(U32.from_nat(off), a1), 1n, 4n, pure.byte(233, o), pure.u32(U32.from_nat(off), a1)), {==}),
    pure.then(o, b1, Ob.Out.bytes([73, 1, 219, 65, 255, 227], b2), 7n, 16n, pure.bytes([76, 141, 29, 16, 0, 0, 0], o),
      pure.then(b1, b2, Ob.Out.bytes([73, 1, 219, 65, 255, 227], b2), 10n, 6n, pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), b1), pure.bytes([73, 1, 219, 65, 255, 227], b2))))

def pure.je(+off: Nat, +o: Ob.Out) -> Pure(o, Ob.Out.je(off, o), 25n):
  +a1 = Ob.Out.bytes([15, 132], o)
  +b1 = Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o)
  +b2 = Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), b1)
  pure.if(Ob.Jmp.short(off),
    o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.bytes([15, 132], o1)),
    o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o1))),
    o, 25n,
    pure.weaken(o, Ob.Out.u32(U32.from_nat(off), a1), 6n, 25n,
      pure.then(o, a1, Ob.Out.u32(U32.from_nat(off), a1), 2n, 4n, pure.bytes([15, 132], o), pure.u32(U32.from_nat(off), a1)), {==}),
    pure.then(o, b1, Ob.Out.bytes([73, 1, 219, 65, 255, 227], b2), 9n, 16n, pure.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o),
      pure.then(b1, b2, Ob.Out.bytes([73, 1, 219, 65, 255, 227], b2), 10n, 6n, pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), b1), pure.bytes([73, 1, 219, 65, 255, 227], b2))))

# Pure projections
# ----------------

def pure.tabs(-a: Ob.Out, -b: Ob.Out, -k: Nat, p: Pure(a, b, k)) -> {tabs(b) == tabs(a) : Ob.Tables}:
  (ht, _) = p
  ht

def pure.ok(-a: Ob.Out, -b: Ob.Out, -k: Nat, p: Pure(a, b, k), h: Ok(a)) -> Ok(b):
  (_, (ho, _)) = p
  ho(h)

def pure.le(-a: Ob.Out, -b: Ob.Out, -k: Nat, p: Pure(a, b, k)) -> Le(size(b), Nat.add(k, size(a))):
  (_, (_, hs)) = p
  hs

# Branch join helpers
# -------------------

def if_join.tabs(+o_t: Ob.Out, oa: Ob.Out, ob: Ob.Out) -> {tabs(Ob.Out.if.join(o_t, oa, ob)) == tabs(ob) : Ob.Tables}:
  match oa ob:
    case Ob.Out{+na, +wa, +psa, +sa, +ta} Ob.Out{+nb, +wb, +psb, +sb, +tb}:
      +o1 = Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o_t)
      +o2 = Ob.Out.cat(o1, Ob.Out{na, wa, psa, sa, ta})
      +o3 = Ob.Out.jmp(sb, o2)
      cat.tabs(o3, Ob.Out{nb, wb, psb, sb, tb})

def when_join.tabs(+o_t: Ob.Out, oa: Ob.Out) -> {tabs(Ob.Out.when.join(o_t, oa)) == tabs(oa) : Ob.Tables}:
  match oa:
    case Ob.Out{+na, +wa, +psa, +sa, +ta}:
      +o1 = Ob.Out.je(sa, o_t)
      cat.tabs(o1, Ob.Out{na, wa, psa, sa, ta})

def if_join.ok(+o_t: Ob.Out, oa: Ob.Out, ob: Ob.Out, ht: Ok(o_t), ha: Ok(oa), hb: Ok(ob)) -> Ok(Ob.Out.if.join(o_t, oa, ob)):
  match oa ob:
    case Ob.Out{+na, +wa, +psa, +sa, +ta} Ob.Out{+nb, +wb, +psb, +sb, +tb}:
      +o1 = Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o_t)
      +o2 = Ob.Out.cat(o1, Ob.Out{na, wa, psa, sa, ta})
      +o3 = Ob.Out.jmp(sb, o2)
      cat.ok(o3, Ob.Out{nb, wb, psb, sb, tb}, pure.ok(o2, o3, 23n, pure.jmp(sb, o2), cat.ok(o1, Ob.Out{na, wa, psa, sa, ta}, pure.ok(o_t, o1, 25n, pure.je(Nat.add(sa, Ob.Jmp.len(sb)), o_t), ht), ha)), hb)

def when_join.ok(+o_t: Ob.Out, oa: Ob.Out, ht: Ok(o_t), ha: Ok(oa)) -> Ok(Ob.Out.when.join(o_t, oa)):
  match oa:
    case Ob.Out{+na, +wa, +psa, +sa, +ta}:
      +o1 = Ob.Out.je(sa, o_t)
      cat.ok(o1, Ob.Out{na, wa, psa, sa, ta}, pure.ok(o_t, o1, 25n, pure.je(sa, o_t), ht), ha)

def if_join.size(+o_t: Ob.Out, oa: Ob.Out, ob: Ob.Out) -> Le(size(Ob.Out.if.join(o_t, oa, ob)), Nat.add(48n, Nat.add(size(o_t), Nat.add(size(oa), size(ob))))):
  match oa ob:
    case Ob.Out{+na, +wa, +psa, +sa, +ta} Ob.Out{+nb, +wb, +psb, +sb, +tb}:
      +o1 = Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o_t)
      +o2 = Ob.Out.cat(o1, Ob.Out{na, wa, psa, sa, ta})
      +o3 = Ob.Out.jmp(sb, o2)
      h1 = pure.le(o_t, o1, 25n, pure.je(Nat.add(sa, Ob.Jmp.len(sb)), o_t))
      h3 = pure.le(o2, o3, 23n, pure.jmp(sb, o2))
      h2 = le.mono.l(size(o1), 25n+size(o_t), sa, h1)
      h4 = K.le.trans(size(o3), 23n+Nat.add(size(o1), sa), 23n+Nat.add(25n+size(o_t), sa), (%cat.size(o1, Ob.Out{na, wa, psa, sa, ta}) : Le(size(o3), 23n+_); h3), K.le.mono(23n, Nat.add(size(o1), sa), Nat.add(25n+size(o_t), sa), h2))
      %Equal.sym(Nat, size(Ob.Out.cat(o3, Ob.Out{nb, wb, psb, sb, tb})), Nat.add(size(o3), sb), cat.size(o3, Ob.Out{nb, wb, psb, sb, tb})) : Le(_, Nat.add(48n, Nat.add(size(o_t), Nat.add(sa, sb))))
      %K.add.assoc(size(o_t), sa, sb) : Le(Nat.add(size(o3), sb), 48n+_)
      le.mono.l(size(o3), 48n+Nat.add(size(o_t), sa), sb, h4)

def when_join.size(+o_t: Ob.Out, oa: Ob.Out) -> Le(size(Ob.Out.when.join(o_t, oa)), Nat.add(25n, Nat.add(size(o_t), size(oa)))):
  match oa:
    case Ob.Out{+na, +wa, +psa, +sa, +ta}:
      +o1 = Ob.Out.je(sa, o_t)
      h1 = pure.le(o_t, o1, 25n, pure.je(sa, o_t))
      %Equal.sym(Nat, size(Ob.Out.cat(o1, Ob.Out{na, wa, psa, sa, ta})), Nat.add(size(o1), sa), cat.size(o1, Ob.Out{na, wa, psa, sa, ta})) : Le(_, Nat.add(25n, Nat.add(size(o_t), sa)))
      le.mono.l(size(o1), 25n+size(o_t), sa, h1)

# Push.with generic combinators (for label/def instructions)
# ----------------------------------------------------------

def push_with.ok.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, hf: @+r: U32 -> Ok(f(r, o))) -> Ok(Ob.Push.with.if(in_reg, ctx, d, f, o)):
  match in_reg:
    case True{}:
      hf(Ob.Slot.reg(d))
    case False{}:
      +o1 = f(Ob.R.r11(), o)
      pure.ok(o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), 15n, pure.store_slot(ctx, d, Ob.R.r11(), o1), hf(Ob.R.r11()))

def push_with.ok(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, hf: @+r: U32 -> Ok(f(r, o))) -> Ok(Ob.Push.with(ctx, d, f, o)):
  push_with.ok.if(U32.is_lt(d, 8), ctx, d, f, o, hf)

def push_with.le.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, +k: Nat, hf: @+r: U32 -> Le(size(f(r, o)), Nat.add(k, size(o)))) -> Le(size(Ob.Push.with.if(in_reg, ctx, d, f, o)), Nat.add(Nat.add(k, 15n), size(o))):
  match in_reg:
    case True{}:
      K.le.trans(size(f(Ob.Slot.reg(d), o)), Nat.add(k, size(o)), Nat.add(Nat.add(k, 15n), size(o)), hf(Ob.Slot.reg(d)),
        le.mono.l(k, Nat.add(k, 15n), size(o), (%K.add.zero(k) : Le(_, Nat.add(k, 15n)); K.le.mono(k, 0n, 15n, {==}))))
    case False{}:
      +o1 = f(Ob.R.r11(), o)
      K.le.trans(size(Ob.Store.slot(ctx, d, Ob.R.r11(), o1)), 15n+size(o1), Nat.add(Nat.add(k, 15n), size(o)),
        pure.le(o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), 15n, pure.store_slot(ctx, d, Ob.R.r11(), o1)),
        (%swap(k, 15n, size(o)) : Le(15n+size(o1), _); K.le.mono(15n, size(o1), Nat.add(k, size(o)), hf(Ob.R.r11()))))

def push_with.le(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, +k: Nat, hf: @+r: U32 -> Le(size(f(r, o)), Nat.add(k, size(o)))) -> Le(size(Ob.Push.with(ctx, d, f, o)), Nat.add(Nat.add(k, 15n), size(o))):
  push_with.le.if(U32.is_lt(d, 8), ctx, d, f, o, k, hf)

def part.size.le(r: Ob.Named, +n: Nat, +w: U32, +ps: Ob.Seq, +z: Nat, +m: Nat, h: @+p: Ob.Part -> @-tb: Ob.Tables -> ({r == Ob.Named{p, tb} : Ob.Named} -> Le(Ob.Part.size(p), m))) -> Le(size(Ob.Out.part(r, n, w, ps, z)), Nat.add(m, z)):
  match r:
    case Ob.Named{+p, +tb}:
      le.mono.l(Ob.Part.size(p), m, z, h(p, tb, {==}))

def added.size(a: Ob.Added, g: Nm.Trie<Ob.Place> -> Ob.Tables, f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: Ob.Seq, +z: Nat, +m: Nat, h: @+q: Ob.Place -> Le(Ob.Part.size(f(q)), m)) -> Le(size(Ob.Out.part(Ob.Added.named(a, g, f), n, w, ps, z)), Nat.add(m, z)):
  match a:
    case Ob.Added{_, +q}:
      le.mono.l(Ob.Part.size(f(q)), m, z, h(q))

def label.size(o: Ob.Out, +k: List<&2, Word(8n)>, f: Ob.Place -> Ob.Part, +m: Nat, h: @+q: Ob.Place -> Le(Ob.Part.size(f(q)), m)) -> Le(size(Ob.Out.label(k, f, o)), Nat.add(m, size(o))):
  match o:
    case Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      added.size(Ob.Table.add(k, ls), ls2 => Ob.Tables{ls2, cs, vs, ts}, f, n, w, ps, z, m, h)

def def.size(s: Nt.Side, o: Ob.Out, +k: List<&2, Word(8n)>, f: Ob.Place -> Ob.Part, +m: Nat, h: @+q: Ob.Place -> Le(Ob.Part.size(f(q)), m)) -> Le(size(Ob.Out.def(s, k, f, o)), Nat.add(m, size(o))):
  match s o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      added.size(Ob.Table.add(k, cs), cs2 => Ob.Tables{ls, cs2, vs, ts}, f, n, w, ps, z, m, h)
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      added.size(Ob.Table.add(k, vs), vs2 => Ob.Tables{ls, cs, vs2, ts}, f, n, w, ps, z, m, h)
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      added.size(Ob.Table.add(k, ts), ts2 => Ob.Tables{ls, cs, vs, ts2}, f, n, w, ps, z, m, h)

def push_with.tabs.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, -P: Ob.Tables -> Data, hf: @+r: U32 -> P(tabs(f(r, o)))) -> P(tabs(Ob.Push.with.if(in_reg, ctx, d, f, o))):
  match in_reg:
    case True{}:
      hf(Ob.Slot.reg(d))
    case False{}:
      +o1 = f(Ob.R.r11(), o)
      %Equal.sym(Ob.Tables, tabs(Ob.Store.slot(ctx, d, Ob.R.r11(), o1)), tabs(o1), pure.tabs(o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), 15n, pure.store_slot(ctx, d, Ob.R.r11(), o1))) : P(_)
      hf(Ob.R.r11())

def push_with.tabs(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, -P: Ob.Tables -> Data, hf: @+r: U32 -> P(tabs(f(r, o)))) -> P(tabs(Ob.Push.with(ctx, d, f, o))):
  push_with.tabs.if(U32.is_lt(d, 8), ctx, d, f, o, P, hf)

# Per-instruction Pure lemmas for Out.code
# ----------------------------------------

def pure.load(+off: U32, +ctx: Ob.Ctx, +a: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.load(off, ctx, a, o), 50n):
  pure.if(U32.is_lt(off, 2147483648),
    o1 => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)))),
    o1 => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)))))),
    o, 50n,
    (
      +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
      +o2 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o1)
      +o3 = Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, o2)
      pure.weaken(o, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 41n, 50n,
        pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 15n, 26n, pure.load_slot(ctx, a, Ob.R.r11(), o),
          pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 3n, 23n, pure.mov32(Ob.R.r11(), Ob.R.r11(), o1),
            pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 8n, 15n, pure.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, o2),
              pure.store_slot(ctx, a, Ob.R.r11(), o3)))), {==})),
    (
      +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
      +o2 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o1)
      +o3 = Ob.X.imm32(Ob.R.rbx(), off, o2)
      +o4 = Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), o3)
      +o5 = Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, o4)
      pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.r11(), o5), 15n, 35n, pure.load_slot(ctx, a, Ob.R.r11(), o),
        pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.r11(), o5), 3n, 32n, pure.mov32(Ob.R.r11(), Ob.R.r11(), o1),
          pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.r11(), o5), 6n, 26n, pure.imm32(Ob.R.rbx(), off, o2),
            pure.then(o3, o4, Ob.Store.slot(ctx, a, Ob.R.r11(), o5), 3n, 23n, pure.rr64(1, Ob.R.r11(), Ob.R.rbx(), o3),
              pure.then(o4, o5, Ob.Store.slot(ctx, a, Ob.R.r11(), o5), 8n, 15n, pure.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, o4),
                pure.store_slot(ctx, a, Ob.R.r11(), o5))))))))

def pure.store(+off: U32, +ctx: Ob.Ctx, +a: U32, +b: U32, +o: Ob.Out) -> Pure(o, Ob.Emit.store(off, ctx, a, b, o), 50n):
  pure.if(U32.is_lt(off, 2147483648),
    o1 => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)))),
    o1 => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)))))),
    o, 50n,
    (
      +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
      +o2 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o1)
      +o3 = Ob.Load.slot(ctx, b, Ob.R.rbx(), o2)
      pure.weaken(o, Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), o3), 41n, 50n,
        pure.then(o, o1, Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), o3), 15n, 26n, pure.load_slot(ctx, a, Ob.R.r11(), o),
          pure.then(o1, o2, Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), o3), 3n, 23n, pure.mov32(Ob.R.r11(), Ob.R.r11(), o1),
            pure.then(o2, o3, Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), o3), 15n, 8n, pure.load_slot(ctx, b, Ob.R.rbx(), o2),
              pure.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), o3)))), {==})),
    (
      +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
      +o2 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o1)
      +o3 = Ob.X.imm32(Ob.R.rbx(), off, o2)
      +o4 = Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), o3)
      +o5 = Ob.Load.slot(ctx, b, Ob.R.rbx(), o4)
      pure.then(o, o1, Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), o5), 15n, 35n, pure.load_slot(ctx, a, Ob.R.r11(), o),
        pure.then(o1, o2, Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), o5), 3n, 32n, pure.mov32(Ob.R.r11(), Ob.R.r11(), o1),
          pure.then(o2, o3, Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), o5), 6n, 26n, pure.imm32(Ob.R.rbx(), off, o2),
            pure.then(o3, o4, Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), o5), 3n, 23n, pure.rr64(1, Ob.R.r11(), Ob.R.rbx(), o3),
              pure.then(o4, o5, Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), o5), 15n, 8n, pure.load_slot(ctx, b, Ob.R.rbx(), o4),
                pure.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), o5))))))))

def pure.load8(+ctx: Ob.Ctx, +a: U32, +o: Ob.Out) -> Pure(o, Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))), 38n):
  +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
  +o2 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o1)
  +o3 = Ob.X.load8_r11(o2)
  pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 15n, 23n, pure.load_slot(ctx, a, Ob.R.r11(), o),
    pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 3n, 20n, pure.mov32(Ob.R.r11(), Ob.R.r11(), o1),
      pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 5n, 15n, pure.load8_r11(o2),
        pure.store_slot(ctx, a, Ob.R.r11(), o3))))

def pure.store8(+ctx: Ob.Ctx, +a: U32, +b: U32, +o: Ob.Out) -> Pure(o, Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))), 37n):
  +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
  +o2 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o1)
  +o3 = Ob.Load.slot(ctx, b, Ob.R.rbx(), o2)
  pure.then(o, o1, Ob.X.store8_r11_bl(o3), 15n, 22n, pure.load_slot(ctx, a, Ob.R.r11(), o),
    pure.then(o1, o2, Ob.X.store8_r11_bl(o3), 3n, 19n, pure.mov32(Ob.R.r11(), Ob.R.r11(), o1),
      pure.then(o2, o3, Ob.X.store8_r11_bl(o3), 15n, 4n, pure.load_slot(ctx, b, Ob.R.rbx(), o2),
        pure.store8_r11_bl(o3))))

def pure.grow(+ctx: Ob.Ctx, +a: U32, +o: Ob.Out) -> Pure(o, Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))), 41n):
  +o1 = Ob.Load.slot(ctx, a, Ob.R.rbx(), o)
  +o2 = Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o1)
  pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.rbx(), o2), 15n, 26n, pure.load_slot(ctx, a, Ob.R.rbx(), o),
    pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.rbx(), o2), 11n, 15n, pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o1),
      pure.store_slot(ctx, a, Ob.R.rbx(), o2)))

def pure.flat_load(+ctx: Ob.Ctx, +a: U32, +o: Ob.Out) -> Pure(o, Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))), 41n):
  +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
  +o2 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o1)
  +o3 = Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, o2)
  pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 15n, 26n, pure.load_slot(ctx, a, Ob.R.r11(), o),
    pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 3n, 23n, pure.mov32(Ob.R.r11(), Ob.R.r11(), o1),
      pure.then(o2, o3, Ob.Store.slot(ctx, a, Ob.R.r11(), o3), 8n, 15n, pure.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, o2),
        pure.store_slot(ctx, a, Ob.R.r11(), o3))))

def pure.flat_store(+ctx: Ob.Ctx, +a: U32, +b: U32, +o: Ob.Out) -> Pure(o, Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))), 41n):
  +o1 = Ob.Load.slot(ctx, a, Ob.R.r11(), o)
  +o2 = Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o1)
  +o3 = Ob.Load.slot(ctx, b, Ob.R.rbx(), o2)
  pure.then(o, o1, Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), o3), 15n, 26n, pure.load_slot(ctx, a, Ob.R.r11(), o),
    pure.then(o1, o2, Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), o3), 3n, 23n, pure.mov32(Ob.R.r11(), Ob.R.r11(), o1),
      pure.then(o2, o3, Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), o3), 15n, 8n, pure.load_slot(ctx, b, Ob.R.rbx(), o2),
        pure.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), o3))))

def pure.flat_grow(+ctx: Ob.Ctx, +a: U32, +o: Ob.Out) -> Pure(o, Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))), 41n):
  +o1 = Ob.Load.slot(ctx, a, Ob.R.rbx(), o)
  +o2 = Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o1)
  pure.then(o, o1, Ob.Store.slot(ctx, a, Ob.R.rbx(), o2), 15n, 26n, pure.load_slot(ctx, a, Ob.R.rbx(), o),
    pure.then(o1, o2, Ob.Store.slot(ctx, a, Ob.R.rbx(), o2), 11n, 15n, pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o1),
      pure.store_slot(ctx, a, Ob.R.rbx(), o2)))

def pure.if_test(+ctx: Ob.Ctx, +d0: U32, +o: Ob.Out) -> Pure(o, Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o)), 18n):
  +o1 = Ob.Load.slot(ctx, d0, Ob.R.r11(), o)
  pure.then(o, o1, Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), o1), 15n, 3n, pure.load_slot(ctx, d0, Ob.R.r11(), o), pure.rr32(133, Ob.R.r11(), Ob.R.r11(), o1))



