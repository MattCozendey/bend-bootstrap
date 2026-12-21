import Base
import ../../Shared/shared.bend as Sd
import ../i32/impl.bend as Old
import ./facts.bend as F
import ./decode_module.bend as Dm
import ./run_inst.bend as In

# Decoding: the bytes of a data segment
# =====================================
#
# The old decoder (Wasm/i32/impl.bend) reads the bytes of a data segment as a U32 count
# n, then n bytes: the data segment of a module that it reads, if any, has as
# many bytes as a U32 counts (In.ok.len).

# Segments
# --------

def some.inj(-A: Data, -a: A, -b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, z => Maybe.default(&2, A, z, a), Some{a}, Some{b}, e)

# n bytes taken are n bytes
def take(n: Nat, +bs: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.take(n, bs) == Some{Old.Wasm.Decoded{c, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {F.len(c) == n : Nat}:
  match n:
    case 0n:
      F.od.inj(List<&2, Word(8n)>, {F.len(c) == 0n : Nat}, Nil{}, bs, c, r, h, +ec => +er =>
        %ec : {F.len(_) == 0n : Nat}
        {==})
    case 1n+(+p):
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<List<&2, Word(8n)>>, {F.len(c) == 1n+p : Nat}, Old.Wasm.Decoded{c, r}, h)
        case Con{+b, +rest}:
          F.ocons.inv(Word(8n), {F.len(c) == 1n+p : Nat}, b, Old.Wasm.decode.take(p, rest), c, r, h,
            +ys => +r1 => +em => +ec => +er =>
              %ec : {F.len(_) == 1n+p : Nat}
              Equal.cong(Nat, Nat, x => 1n+x, F.len(ys), p, take(p, rest, ys, r1, em)))

def count.if(z: Bool, +u: U32, +r2: List<&2, Word(8n)>, +m: Nat, +r1: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.count.if(z, u, r2) == Some{Old.Wasm.Decoded{m, r1}} : Maybe<&2, Old.Wasm.Decoded<Nat>>},
  ht: {Old.Wasm.decode.take(m, r1) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> In.ok.bytes(y):
  match z:
    case True{}:
      F.od.inj(Nat, In.ok.bytes(y), U32.to_nat(u), r2, m, r1, h, +em => +er =>
        (u, Equal.trans(Nat, F.len(y), m, U32.to_nat(u), take(m, r1, y, r, ht), Equal.sym(Nat, U32.to_nat(u), m, em))))
    case False{}:
      F.none.some(Old.Wasm.Decoded<Nat>, In.ok.bytes(y), Old.Wasm.Decoded{m, r1}, h)

# a list of bytes: a U32 count, then as many bytes
def bytes(+bs: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.bytes(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> In.ok.bytes(y):
  F.obind.inv(Nat, List<&2, Word(8n)>, In.ok.bytes(y), Old.Wasm.decode.count(bs), n => r => Old.Wasm.decode.take(n, r), Old.Wasm.Decoded{y, r}, h,
    +m => +r1 => +e1 => +e2 =>
      F.obind.inv(U32, Nat, In.ok.bytes(y), Old.Wasm.decode.u32(bs), +n => +r => Old.Wasm.decode.count.if(Old.Wasm.has(r, n), n, r), Old.Wasm.Decoded{m, r1}, e1,
        +u => +r2 => +e3 => +e4 =>
          count.if(Old.Wasm.has(r2, u), u, r2, m, r1, y, r, e4, e2)))

# an active data segment: its offset, then its bytes
def active(+bs: List<&2, Word(8n)>, +seg: Old.Wasm.Segment, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.data.active(bs) == Some{Old.Wasm.Decoded{seg, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> In.ok.seg(Some{seg}):
  F.obind.inv(U32, Old.Wasm.Segment, In.ok.seg(Some{seg}), Old.Wasm.decode.byte(65, bs),
    c => r => Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.sleb(32n, r), k => r2 =>
      Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.byte(11, r2), e => r3 =>
        Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Segment, Old.Wasm.decode.bytes(r3), b => r4 =>
          Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}}))), Old.Wasm.Decoded{seg, r}, h, +c1 => +r1 => +e1 => +e2 =>
    F.obind.inv(U32, Old.Wasm.Segment, In.ok.seg(Some{seg}), Old.Wasm.decode.sleb(32n, r1),
      k => r2 => Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.byte(11, r2), e => r3 =>
        Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Segment, Old.Wasm.decode.bytes(r3), b => r4 =>
          Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}})), Old.Wasm.Decoded{seg, r}, e2, +k => +r2 => +e3 => +e4 =>
      F.obind.inv(U32, Old.Wasm.Segment, In.ok.seg(Some{seg}), Old.Wasm.decode.byte(11, r2),
        e => r3 => Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Segment, Old.Wasm.decode.bytes(r3), b => r4 =>
          Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}}), Old.Wasm.Decoded{seg, r}, e4, +c2 => +r3 => +e5 => +e6 =>
        F.obind.inv(List<&2, Word(8n)>, Old.Wasm.Segment, In.ok.seg(Some{seg}), Old.Wasm.decode.bytes(r3),
          b => r4 => Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}}, Old.Wasm.Decoded{seg, r}, e6, +b => +r4 => +e7 => +e8 =>
            F.od.inj(Old.Wasm.Segment, In.ok.seg(Some{seg}), Old.Wasm.Segment{k, b}, r4, seg, r, e8, +es => +er4 =>
              %es : In.ok.seg(Some{_})
              bytes(r3, b, r4, e7))))))

def memory(z: Bool, t: Bool, +r1: List<&2, Word(8n)>, +seg: Old.Wasm.Segment, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.data.memory(z, t, r1), x => r2 => Old.Wasm.decode.data.active(r2)) ==
    Some{Old.Wasm.Decoded{seg, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> In.ok.seg(Some{seg}):
  F.obind.inv(U32, Old.Wasm.Segment, In.ok.seg(Some{seg}), Old.Wasm.decode.data.memory(z, t, r1), x => r2 => Old.Wasm.decode.data.active(r2),
    Old.Wasm.Decoded{seg, r}, h, +x => +r2 => +e1 => +e2 =>
      active(r2, seg, r, e2))

# a data segment: its flag and memory, then the rest of an active segment
def data(+bs: List<&2, Word(8n)>, +seg: Old.Wasm.Segment, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.data(bs) == Some{Old.Wasm.Decoded{seg, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> In.ok.seg(Some{seg}):
  F.obind.inv(U32, Old.Wasm.Segment, In.ok.seg(Some{seg}), Old.Wasm.decode.u32(bs),
    +flag => r => Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.data.memory(U32.is_zero(flag), U32.is_eq(flag, 2), r), x => r2 => Old.Wasm.decode.data.active(r2)),
    Old.Wasm.Decoded{seg, r}, h, +flag => +r1 => +e1 => +e2 =>
      memory(U32.is_zero(flag), U32.is_eq(flag, 2), r1, seg, r, e2))

# The data section
# ----------------

# every segment of ss is of In.ok.bytes
def all(ss: List<&2, Old.Wasm.Segment>) -> Type:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      In.ok.seg(Some{s}) & all(rest)

def items(n: Nat, +bs: List<&2, Word(8n)>, +xs: List<&2, Old.Wasm.Segment>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.items(~Old.Wasm.Segment, ~Old.Wasm.decode.data, n, bs) == Some{Old.Wasm.Decoded{xs, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Old.Wasm.Segment>>>}
) -> all(xs):
  match n:
    case 0n:
      F.od.inj(List<&2, Old.Wasm.Segment>, all(xs), Nil{}, bs, xs, r, h, +ex => +er =>
        %ex : all(_)
        Unit{})
    case 1n+(+p):
      F.obind.inv(Old.Wasm.Segment, List<&2, Old.Wasm.Segment>, all(xs), Old.Wasm.decode.data(bs),
        x => r => Old.Wasm.decode.cons(Old.Wasm.Segment, x, Old.Wasm.decode.items(~Old.Wasm.Segment, ~Old.Wasm.decode.data, p, r)),
        Old.Wasm.Decoded{xs, r}, h, +x => +r1 => +e1 => +e2 =>
          F.ocons.inv(Old.Wasm.Segment, all(xs), x, Old.Wasm.decode.items(~Old.Wasm.Segment, ~Old.Wasm.decode.data, p, r1), xs, r, e2,
            +ys => +r3 => +em => +ec => +er =>
              %ec : all(_)
              (data(bs, x, r1, e1), items(p, r1, ys, r3, em))))

def vec(+bs: List<&2, Word(8n)>, +xs: List<&2, Old.Wasm.Segment>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.vec(~Old.Wasm.Segment, ~Old.Wasm.decode.data, bs) == Some{Old.Wasm.Decoded{xs, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Old.Wasm.Segment>>>}
) -> all(xs):
  F.obind.inv(Nat, List<&2, Old.Wasm.Segment>, all(xs), Old.Wasm.decode.count(bs), n => r => Old.Wasm.decode.items(~Old.Wasm.Segment, ~Old.Wasm.decode.data, n, r),
    Old.Wasm.Decoded{xs, r}, h, +m => +r1 => +e1 => +e2 =>
      items(m, r1, xs, r, e2))

# the segments of the data section, if any
def part(c: Maybe<&2, List<&2, Word(8n)>>, +ss: List<&2, Old.Wasm.Segment>,
  h: {Old.Wasm.decode.part(~Old.Wasm.Segment, ~Old.Wasm.decode.data, c) == Some{ss} : Maybe<&2, List<&2, Old.Wasm.Segment>>}
) -> all(ss):
  match c:
    case None{}:
      %some.inj(List<&2, Old.Wasm.Segment>, Nil{}, ss, h) : all(_)
      Unit{}
    case Some{+bs}:
      F.odone.inv(List<&2, Old.Wasm.Segment>, all(ss), Old.Wasm.decode.vec(~Old.Wasm.Segment, ~Old.Wasm.decode.data, bs), ss, h, e =>
        vec(bs, ss, Nil{}, e))

def one.of(ls: List<&2, Old.Wasm.Segment>, +seg: Maybe<&2, Old.Wasm.Segment>, ha: all(ls),
  h: {Old.Wasm.decode.one(Old.Wasm.Segment, Some{ls}) == Some{seg} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}
) -> In.ok.seg(seg):
  match ls:
    case Nil{}:
      %some.inj(Maybe<&2, Old.Wasm.Segment>, None{}, seg, h) : In.ok.seg(_)
      Unit{}
    case Con{+x, rest}:
      match rest:
        case Nil{}:
          (hx, hr) = ha
          %some.inj(Maybe<&2, Old.Wasm.Segment>, Some{x}, seg, h) : In.ok.seg(_)
          hx
        case Con{y, rest2}:
          F.none.some(Maybe<&2, Old.Wasm.Segment>, In.ok.seg(seg), seg, h)

# the data segment of the data section, if any
def one(+c: Maybe<&2, List<&2, Word(8n)>>, +seg: Maybe<&2, Old.Wasm.Segment>,
  h: {Old.Wasm.decode.one(Old.Wasm.Segment, Old.Wasm.decode.part(~Old.Wasm.Segment, ~Old.Wasm.decode.data, c)) == Some{seg} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}
) -> In.ok.seg(seg):
  Dm.oone.inv(Old.Wasm.Segment, In.ok.seg(seg), Old.Wasm.decode.part(~Old.Wasm.Segment, ~Old.Wasm.decode.data, c), seg, h, +ls => +e1 => +e2 =>
    one.of(ls, seg, part(c, ls, e1), e2))

# Modules
# -------

def parts(+ks: List<&2, Old.Wasm.Section>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module.parts(ks) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> In.ok.len(o):
  Dm.oparts.inv(In.ok.len(o), Old.Wasm.decode.part(~Old.Wasm.Type, ~Old.Wasm.decode.functype, Old.Wasm.sections.find(ks, 1)),
    Old.Wasm.decode.part(~U32, ~Old.Wasm.decode.u32, Old.Wasm.sections.find(ks, 3)),
    Old.Wasm.decode.one(Old.Wasm.Limits, Old.Wasm.decode.part(~Old.Wasm.Limits, ~Old.Wasm.decode.limits, Old.Wasm.sections.find(ks, 5))),
    Old.Wasm.decode.part(~Old.Wasm.Export, ~Old.Wasm.decode.export, Old.Wasm.sections.find(ks, 7)),
    Old.Wasm.decode.part(~Old.Wasm.Code, ~Old.Wasm.decode.code, Old.Wasm.sections.find(ks, 10)),
    Old.Wasm.decode.one(Old.Wasm.Segment, Old.Wasm.decode.part(~Old.Wasm.Segment, ~Old.Wasm.decode.data, Old.Wasm.sections.find(ks, 11))), o, h,
    +ts => +idx => +mem => +es => +cs => +seg => +fs => +e1 => +e3 => +e5 => +e7 => +e10 => +e11 => +ef => +eo =>
      %eo : In.ok.len(_)
      one(Old.Wasm.sections.find(ks, 11), seg, e11))

def ord(ok: Bool, +ks: List<&2, Old.Wasm.Section>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module.if(ok, ks) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> In.ok.len(o):
  match ok:
    case False{}:
      F.none.some(Old.Wasm.Module, In.ok.len(o), o, h)
    case True{}:
      parts(ks, o, h)

def secs(m: Maybe<&2, List<&2, Old.Wasm.Section>>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module.sections(m) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> In.ok.len(o):
  match m:
    case None{}:
      F.none.some(Old.Wasm.Module, In.ok.len(o), o, h)
    case Some{+ss}:
      +ks = Old.Wasm.sections.drop_custom(ss)
      ord(Old.Wasm.sections.is_ordered(ks, 0), ks, o, h)

def header(m: Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module.header(m) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> In.ok.len(o):
  match m:
    case None{}:
      F.none.some(Old.Wasm.Module, In.ok.len(o), o, h)
    case Some{Old.Wasm.Decoded{+hd, +rest}}:
      secs(Old.Wasm.decode.sections.if(Sd.Name.is_eq(hd, Old.Wasm.header()), rest), o, h)

# the data segment of a module that the old decoder reads, if any, has as
# many bytes as a U32 counts
def len(+w: List<&2, Word(8n)>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module(w) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> In.ok.len(o):
  header(Old.Wasm.decode.take(8n, w), o, h)
