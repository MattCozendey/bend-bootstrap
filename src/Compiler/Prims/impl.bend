import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm

# Primitives
# ==========
#
# The defs of a book that are Base's functions on numbers: for a call of one of
# them the compiler may use a machine instruction. A def of a book is one of
# them when its body is the one that `bend -o` writes for Base, and when each
# def that it calls is the right one too. So this file has the bodies of these
# functions, and of all the functions that they call.
#
# A function of Base has its name. A function on bytes can have any name: it is
# found by its body alone.

# Types
# -----

# named after its def: word_shl_put is Word.shl.put
# the functions of src/Shared/f32.bend and of what they call
type Flt is Data:
  Flt.f32_bits{}
  Flt.lit_2143289344{}
  Flt.f32_nan{}
  Flt.f32_canon_if{}
  Flt.lit_2147483647{}
  Flt.lit_2139095041{}
  Flt.f32_canon{}
  Flt.f32_out{}
  Flt.sd_cat{}
  Flt.pack_of{}
  Flt.sd_high{}
  Flt.sd_split{}
  Flt.pack{}
  Flt.inf{}
  Flt.zero{}
  Flt.round_if{}
  Flt.sd_is_zero{}
  Flt.lit_2{}
  Flt.lit_65536{}
  Flt.offset{}
  Flt.bias{}
  Flt.emin{}
  Flt.sd_resize{}
  Flt.dir_is_up{}
  Flt.round_field{}
  Flt.inf_field{}
  Flt.round_bits{}
  Flt.round_up{}
  Flt.jam{}
  Flt.shr_jam_step{}
  Flt.shr_jam{}
  Flt.lit_3{}
  Flt.round_final{}
  Flt.round_wide{}
  Flt.normalize_if{}
  Flt.sd_msb_go{}
  Flt.sd_msb{}
  Flt.normalize{}
  Flt.round{}
  Flt.class_round{}
  Flt.real_resize{}
  Flt.sum_diff{}
  Flt.sum_signed{}
  Flt.sum_align{}
  Flt.sum_of{}
  Flt.sum{}
  Flt.add_class{}
  Flt.sd_push{}
  Flt.sd_top{}
  Flt.classify_of{}
  Flt.sd_is_ones{}
  Flt.classify_mag{}
  Flt.classify_sign{}
  Flt.unpack_sign{}
  Flt.unpack_of{}
  Flt.unpack{}
  Flt.classify{}
  Flt.add{}
  Flt.f32_add{}
  Flt.with_sign{}
  Flt.width{}
  Flt.neg{}
  Flt.sub{}
  Flt.f32_sub{}
  Flt.real_mul{}
  Flt.mul_of{}
  Flt.class_sign{}
  Flt.mul_class{}
  Flt.mul{}
  Flt.f32_mul{}
  Flt.real_div_of{}
  Flt.sd_divmod_fin{}
  Flt.sd_divmod_shl{}
  Flt.sd_divmod_rec{}
  Flt.sd_divmod{}
  Flt.real_div{}
  Flt.div_of{}
  Flt.div_class{}
  Flt.div{}
  Flt.f32_div{}
  Flt.real_sqrt_of{}
  Flt.isqrt_step{}
  Flt.isqrt{}
  Flt.real_sqrt{}
  Flt.sqrt_num{}
  Flt.sqrt_class{}
  Flt.sqrt{}
  Flt.f32_sqrt{}
  Flt.lsb{}
  Flt.real_integral_of{}
  Flt.real_integral{}
  Flt.integral_class{}
  Flt.integral{}
  Flt.f32_floor{}
  Flt.f32_ceil{}
  Flt.f32_trunc{}
  Flt.convert_u{}
  Flt.f32_convert{}

type Prim is Data:
  Prim.nat_add{}
  Prim.nat_sub{}
  Prim.nat_mul{}
  Prim.nat_double{}
  Prim.nat_cmp{}
  Prim.nat_is_eq{}
  Prim.nat_is_ne{}
  Prim.nat_is_lt{}
  Prim.nat_is_le{}
  Prim.nat_is_gt{}
  Prim.nat_is_ge{}
  Prim.nat_min{}
  Prim.nat_max{}
  Prim.word_cmp{}
  Prim.word_to_nat{}
  Prim.u32_add{}
  Prim.u32_sub{}
  Prim.u32_mul{}
  Prim.u32_and{}
  Prim.u32_or{}
  Prim.u32_xor{}
  Prim.u32_not{}
  Prim.u32_inc{}
  Prim.u32_shl{}
  Prim.u32_shr{}
  Prim.u32_shln{}
  Prim.u32_shrn{}
  Prim.u32_cmp{}
  Prim.u32_is_eq{}
  Prim.u32_is_ne{}
  Prim.u32_is_lt{}
  Prim.u32_is_le{}
  Prim.u32_is_gt{}
  Prim.u32_is_ge{}
  Prim.u32_is_zero{}
  Prim.u32_min{}
  Prim.u32_max{}
  Prim.u32_to_nat{}
  Prim.u32_from_nat{}
  Prim.byte_is_eq{}
  Prim.byte_from_u32{}
  Prim.byte_to_u32{}
  # what the ones above call; spec.bend has no law about these
  Prim.bool_not{}
  Prim.bool_and{}
  Prim.bool_or{}
  Prim.bool_xor{}
  Prim.bool_cmp{}
  Prim.bool_full_add{}
  Prim.bool_pick{}
  Prim.cmp_is_eq{}
  Prim.cmp_is_lt{}
  Prim.cmp_is_le{}
  Prim.cmp_is_gt{}
  Prim.cmp_is_ge{}
  Prim.word_zero{}
  Prim.word_not{}
  Prim.word_and{}
  Prim.word_or{}
  Prim.word_xor{}
  Prim.word_shl_put{}
  Prim.word_shl{}
  Prim.word_shr_pad{}
  Prim.word_shr{}
  Prim.word_cmp_fin{}
  Prim.word_inc{}
  Prim.word_adc{}
  Prim.word_add{}
  Prim.word_sub{}
  Prim.word_mul_go{}
  Prim.word_mul{}
  Prim.word_low{}
  Prim.word_pad{}
  Prim.u32_lit0{}
  Prim.word_shl_out_con{}
  Prim.word_shl_out{}
  Prim.u32_divmod_go_fin{}
  Prim.u32_divmod_go_shl{}
  Prim.u32_divmod_go_rec{}
  Prim.u32_divmod_go{}
  Prim.u32_div_fin{}
  Prim.u32_div_if{}
  Prim.u32_div{}
  Prim.u32_mod_fin{}
  Prim.u32_mod_if{}
  Prim.u32_mod{}
  Prim.nat_divmod_go{}
  Prim.nat_divmod{}
  Prim.u32_lit1{}
  Prim.u32_lit_5{}
  Prim.u32_lit_3{}
  Prim.u32_lit_f{}
  Prim.u32_lit_01{}
  Prim.bool_to_u32{}
  Prim.u32_log2_go{}
  Prim.u32_popcount{}
  Prim.u32_ctz{}
  Prim.u32_log2{}
  Prim.flt{f: Flt}

# the term of a def's body, in fewer cells
type Pat is Data:
  # the term t
  Pat.is{t: Bk.Term}
  # the def itself (0n), or the i-th of the defs that it calls
  Pat.def{i: Nat}
  # n λs
  Pat.lam{q: Bk.Quan, n: Nat, f: Pat}
  Pat.app{q: Bk.Quan, f: Pat, x: Pat}
  # f applied at quantity 1 to the variable i
  Pat.on{f: Pat, i: Nat}
  Pat.ann{x: Pat, T: Pat}
  Pat.let{q: Bk.Quan, v: Pat, f: Pat}
  # the constructor k with its fields
  Pat.con1{k: List<&2, Word(8n)>, a: Pat}
  Pat.con2{k: List<&2, Word(8n)>, a: Pat, b: Pat}
  Pat.tup{a: Pat, b: Pat}
  # a match on a Nat, on a Bool, and on a type whose only constructor k has n
  # fields; q: the quantity of the fields
  Pat.nat{q: Bk.Quan, z: Pat, s: Pat}
  Pat.bool{f: Pat, t: Pat}
  Pat.one{k: List<&2, Word(8n)>, n: Nat, q: Bk.Quan, h: Pat}
  # a case of a match, and the parts of the kernel's matches
  Pat.case{k: List<&2, Word(8n)>, n: Nat, q: Bk.Quan, h: Pat, m: Pat}
  Pat.prj{h: Pat}
  Pat.mat{k: List<&2, Word(8n)>, h: Pat, m: Pat}

# the body v of a primitive, and the defs us that it calls, in the order in which
# they come in it
type Row is Data:
  Row{us: List<&2, Prim>, v: Pat}

# a primitive and its name, after Nat. or the like
type Named is Data:
  Named{cs: List<&2, U32>, p: Prim}

# the body of a def is that of p; so the def is p when the defs cs that it calls
# are the primitives us
type Fit is Data:
  Fit{p: Prim, us: List<&2, Prim>, cs: List<&2, List<&2, Word(8n)>>}

# Names and terms
# ---------------

def Name.of(cs: List<&2, U32>) -> List<&2, Word(8n)>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Con{Sd.Byte.from_u32(c), Name.of(rest)}

def Name.zero() -> List<&2, Word(8n)>:
  Name.of([90, 101, 114, 111])

def Name.succ() -> List<&2, Word(8n)>:
  Name.of([83, 117, 99, 99])

def Name.lt() -> List<&2, Word(8n)>:
  Name.of([76, 84])

def Name.eq() -> List<&2, Word(8n)>:
  Name.of([69, 81])

def Name.gt() -> List<&2, Word(8n)>:
  Name.of([71, 84])

# the type and its constructor
def Name.u32() -> List<&2, Word(8n)>:
  Name.of([85, 51, 50])

def Name.tuple() -> List<&2, Word(8n)>:
  Name.of([84, 117, 112, 108, 101])

def Name.word() -> List<&2, Word(8n)>:
  Name.of([87, 111, 114, 100])

def Term.ctor(k: List<&2, Word(8n)>) -> Bk.Term:
  Pg.Program.ctor(k, [])

def Term.pair(a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, a, b}

# n Succs on Zero; one: the label Succ
def Term.nat(n: Nat, +one: Bk.Term, +unit: Bk.Term) -> Bk.Term:
  match n:
    case 0n:
      Term.ctor(Name.zero())
    case 1n+p:
      Term.pair(one, Term.pair(Term.nat(p, one, unit), unit))

def Term.lams(n: Nat, +q: Bk.Quan, f: Bk.Term) -> Bk.Term:
  match n:
    case 0n:
      f
    case 1n+p:
      Bk.Term.Lam{q, Term.lams(p, q, f)}

# h after a match on n fields and the () at their end
def Term.fields(n: Nat, +q: Bk.Quan, unit: List<&2, Word(8n)>, h: Bk.Term) -> Bk.Term:
  match n:
    case 0n:
      Bk.Term.Mat{unit, h, Bk.Term.Efq{}}
    case 1n+p:
      Bk.Term.Prj{Bk.Term.Lam{q, Term.fields(p, q, unit, h)}}

def Term.case(k: List<&2, Word(8n)>, n: Nat, q: Bk.Quan, unit: List<&2, Word(8n)>, h: Bk.Term, m: Bk.Term) -> Bk.Term:
  Bk.Term.Mat{k, Term.fields(n, q, unit, h), m}

def Names.at(ns: List<&2, List<&2, Word(8n)>>, i: Nat) -> List<&2, Word(8n)>:
  match ns i:
    case Nil{} _:
      Nil{}
    case Con{n, _} 0n:
      n
    case Con{_, rest} 1n+p:
      Names.at(rest, p)

# the term that v stands for. ns: the names of its defs; unit: the name ()
def Pat.term(v: Pat, +ns: List<&2, List<&2, Word(8n)>>, +unit: List<&2, Word(8n)>) -> Bk.Term:
  match v:
    case Pat.is{t}:
      t
    case Pat.def{i}:
      Bk.Term.Ref{Names.at(ns, i)}
    case Pat.lam{q, n, f}:
      Term.lams(n, q, Pat.term(f, ns, unit))
    case Pat.app{q, f, x}:
      Bk.Term.App{q, Pat.term(f, ns, unit), Pat.term(x, ns, unit)}
    case Pat.on{f, i}:
      Bk.Term.App{Bk.Quan.Q1{}, Pat.term(f, ns, unit), Bk.Term.Var{i}}
    case Pat.ann{x, T}:
      Bk.Term.Ann{Pat.term(x, ns, unit), Pat.term(T, ns, unit)}
    case Pat.let{q, x, f}:
      Bk.Term.Let{q, Pat.term(x, ns, unit), Pat.term(f, ns, unit)}
    case Pat.con1{k, a}:
      Term.pair(Bk.Term.Lab{k}, Term.pair(Pat.term(a, ns, unit), Bk.Term.Lab{unit}))
    case Pat.con2{k, a, b}:
      Term.pair(Bk.Term.Lab{k}, Term.pair(Pat.term(a, ns, unit), Term.pair(Pat.term(b, ns, unit), Bk.Term.Lab{unit})))
    case Pat.tup{a, b}:
      Term.pair(Pat.term(a, ns, unit), Pat.term(b, ns, unit))
    case Pat.nat{q, z, s}:
      Bk.Term.Prj{Term.case(Name.zero(), 0n, Bk.Quan.Q1{}, unit, Pat.term(z, ns, unit),
        Term.case(Name.succ(), 1n, q, unit, Pat.term(s, ns, unit), Bk.Term.Efq{}))}
    case Pat.bool{f, t}:
      Bk.Term.Prj{Term.case(Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, unit, Pat.term(f, ns, unit),
        Term.case(Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, unit, Pat.term(t, ns, unit), Bk.Term.Efq{}))}
    case Pat.one{k, n, q, h}:
      Bk.Term.Prj{Term.case(k, n, q, unit, Pat.term(h, ns, unit), Bk.Term.Efq{})}
    case Pat.case{k, n, q, h, m}:
      Term.case(k, n, q, unit, Pat.term(h, ns, unit), Pat.term(m, ns, unit))
    case Pat.prj{h}:
      Bk.Term.Prj{Pat.term(h, ns, unit)}
    case Pat.mat{k, h, m}:
      Bk.Term.Mat{k, Pat.term(h, ns, unit), Pat.term(m, ns, unit)}

# Patterns
# --------

def Pat.var(i: Nat) -> Pat:
  Pat.is{Bk.Term.Var{i}}

def Pat.bit(b: Bool) -> Pat:
  Pat.is{Pg.Program.bit(b)}

# the Nat n
def Pat.num(n: Nat) -> Pat:
  Pat.is{Term.nat(n, Bk.Term.Lab{Name.succ()}, Bk.Term.Lab{Pg.Program.name.unit()})}

def Pat.con0(k: List<&2, Word(8n)>) -> Pat:
  Pat.is{Term.ctor(k)}

def Pat.con3(k: List<&2, Word(8n)>, a: Pat, b: Pat, c: Pat) -> Pat:
  Pat.tup{Pat.is{Bk.Term.Lab{k}}, Pat.tup{a, Pat.tup{b, Pat.tup{c, Pat.is{Bk.Term.Lab{Pg.Program.name.unit()}}}}}}

def Pat.succ(a: Pat) -> Pat:
  Pat.con1{Name.succ(), a}

def Pat.wnil() -> Pat:
  Pat.con0(Pg.Program.name.wnil())

def Pat.wcon(a: Pat, b: Pat) -> Pat:
  Pat.con2{Pg.Program.name.wcon(), a, b}

def Pat.lam1(n: Nat, f: Pat) -> Pat:
  Pat.lam{Bk.Quan.Q1{}, n, f}

def Pat.app1(f: Pat, x: Pat) -> Pat:
  Pat.app{Bk.Quan.Q1{}, f, x}

def Pat.app2(f: Pat, x: Pat) -> Pat:
  Pat.app{Bk.Quan.Q2{}, f, x}

# the def f on variables
def Pat.call1(f: Nat, i: Nat) -> Pat:
  Pat.on{Pat.def{f}, i}

def Pat.call2(f: Nat, i: Nat, j: Nat) -> Pat:
  Pat.on{Pat.call1(f, i), j}

def Pat.call3(f: Nat, i: Nat, j: Nat, l: Nat) -> Pat:
  Pat.on{Pat.call2(f, i, j), l}

# a match on a WCon
def Pat.bits(h: Pat) -> Pat:
  Pat.one{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, h}

# a match on a WCon whose first bit is False (f) or True (t)
def Pat.first(f: Pat, t: Pat) -> Pat:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +unit = Pg.Program.name.unit()
  +efq = {Pat.is{Bk.Term.Efq{}} : Pat}
  Pat.prj{Pat.mat{Pg.Program.name.wcon(), Pat.prj{Pat.bool{Pat.prj{Pat.lam{q1, 1n, Pat.mat{unit, f, efq}}}, Pat.prj{Pat.lam{q1, 1n, Pat.mat{unit, t, efq}}}}}, efq}}

# Bodies
# ------

# a for the constructor k, and b for any other one
def Pat.if(k: List<&2, Word(8n)>, a: Bool, b: Bool) -> Pat:
  Pat.prj{Pat.case{k, 0n, Bk.Quan.Q1{}, Pat.bit(a), Pat.lam1(2n, Pat.bit(b))}}

# x => y => f1(f2(x, y))
def Pat.after() -> Pat:
  Pat.lam1(2n, Pat.app1(Pat.def{1n}, Pat.call2(2n, 1n, 0n)))

# x => y => f1(f2(f3(x, y)))
def Pat.after2() -> Pat:
  Pat.lam1(2n, Pat.app1(Pat.def{1n}, Pat.app1(Pat.def{2n}, Pat.call2(3n, 1n, 0n))))

# f1 on the bits of two words
def Pat.both() -> Pat:
  Pat.nat{Bk.Quan.Q1{}, Pat.lam1(2n, Pat.wnil()), Pat.bits(Pat.bits(Pat.wcon(Pat.call2(1n, 3n, 1n), Pat.call3(0n, 4n, 2n, 0n))))}

# Word.adc and Word.adc.con are one def, whose fifth argument says which one:
# one of these labels
def Name.adc() -> List<&2, Word(8n)>:
  Name.of([87, 111, 114, 100, 46, 97, 100, 99])

def Name.adc_con() -> List<&2, Word(8n)>:
  Name.of([87, 111, 114, 100, 46, 97, 100, 99, 46, 99, 111, 110])

# Word.adc for the second flag b, whose bit of the second word is y: a call of
# Word.adc.con
def Pat.adc_bit(b: Bool, y: Pat) -> Pat:
  +word = {Pat.is{Bk.Term.Ref{Name.word()}} : Pat}
  sum = Pat.app2(Pat.app2(Pat.call1(1n, 4n), y), Pat.var(0n))
  Pat.lam1(1n, Pat.ann{
    Pat.app1(Pat.app1(Pat.app1(Pat.call3(0n, 5n, 3n, 1n), Pat.bit(b)), Pat.con1{Name.adc_con(), Pat.con0(Name.adc())}), sum),
    Pat.app1(word, Pat.succ(Pat.var(5n)))})

def Pat.adc() -> Pat:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +wcon = Pg.Program.name.wcon()
  +efq = {Pat.is{Bk.Term.Efq{}} : Pat}
  +adc = Name.adc()
  +word = {Pat.is{Bk.Term.Ref{Name.word()}} : Pat}
  Pat.lam{q1, 5n, Pat.on{Pat.on{Pat.on{Pat.on{Pat.on{Pat.prj{
    Pat.case{adc, 0n, q1,
      Pat.lam{q1, 5n, Pat.on{Pat.on{Pat.on{Pat.on{Pat.on{
        Pat.nat{q2, Pat.lam{q1, 4n, Pat.wnil()}, Pat.one{wcon, 2n, q2, Pat.one{wcon, 2n, q2, Pat.bool{
          Pat.adc_bit(False{}, Pat.var(2n)), Pat.adc_bit(True{}, Pat.call1(2n, 2n))}}}},
        4n}, 3n}, 2n}, 1n}, 0n}},
      Pat.mat{Name.adc_con(), Pat.prj{Pat.one{adc, 0n, q1, Pat.mat{Pg.Program.name.unit(),
        Pat.lam{q1, 5n, Pat.on{Pat.one{Name.tuple(), 2n, q1, Pat.con2{wcon, Pat.var(1n),
          Pat.ann{Pat.on{Pat.app{q1, Pat.on{Pat.call3(0n, 6n, 5n, 4n), 3n}, Pat.con0(adc)}, 0n}, Pat.on{word, 6n}}}}, 0n}}, efq}}}, efq}}},
    0n}, 4n}, 3n}, 2n}, 1n}}

# Word.add and Word.sub; b: the two Bools that Word.adc gets
def Pat.sum(+b: Bool) -> Pat:
  Pat.lam1(3n, Pat.ann{
    Pat.app1(Pat.app1(Pat.app1(Pat.call3(1n, 2n, 1n, 0n), Pat.bit(b)), Pat.con0(Name.adc())), Pat.bit(b)),
    Pat.on{Pat.is{Bk.Term.Ref{Name.word()}}, 2n}})

# Word.mul.go; rec: its call of itself, without the last argument
def Pat.mul_go() -> Pat:
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +rec = Pat.app2(Pat.on{Pat.on{Pat.app2(Pat.def{0n}, Pat.var(4n)), 3n}, 2n}, Pat.call2(1n, 4n, 1n))
  Pat.lam{q2, 1n, Pat.nat{q2, Pat.lam1(1n, Pat.lam{q2, 1n, Pat.lam1(1n, Pat.var(0n))}),
    Pat.first(Pat.lam{q2, 1n, Pat.lam1(1n, Pat.on{rec, 0n})}, Pat.lam{q2, 1n, Pat.lam1(1n, Pat.app1(rec, Pat.call3(2n, 4n, 0n, 1n)))})}}

# f1 on the word of a U32, and on those of two; q: the quantity of the 32n
def Pat.u32_one() -> Pat:
  +u32 = Name.u32()
  Pat.one{u32, 1n, Bk.Quan.Q1{}, Pat.con1{u32, Pat.on{Pat.app1(Pat.def{1n}, Pat.num(32n)), 0n}}}

def Pat.u32_two(q: Bk.Quan) -> Pat:
  +u32 = Name.u32()
  Pat.one{u32, 1n, Bk.Quan.Q1{}, Pat.one{u32, 1n, Bk.Quan.Q1{}, Pat.con1{u32, Pat.on{Pat.on{Pat.app{q, Pat.def{1n}, Pat.num(32n)}, 1n}, 0n}}}}

# f1 as many times as a Nat says
def Pat.times() -> Pat:
  Pat.lam{Bk.Quan.Q2{}, 1n, Pat.nat{Bk.Quan.Q1{}, Pat.var(0n), Pat.app1(Pat.def{1n}, Pat.call2(0n, 1n, 0n))}}

# x => y => f1(U32, f2(x, y), a, b), where a and b are the words of x or y
def Pat.pick(a: Pat, b: Pat) -> Pat:
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +u32 = Name.u32()
  is_lt = Pat.app1(Pat.app1(Pat.def{2n}, Pat.con1{u32, Pat.var(1n)}), Pat.con1{u32, Pat.var(0n)})
  Pat.one{u32, 1n, q2, Pat.one{u32, 1n, q2,
    Pat.app1(Pat.app1(Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.is{Bk.Term.Ref{u32}}}, is_lt), Pat.con1{u32, a}), Pat.con1{u32, b})}}

# Word.low and Word.pad of src/Shared/shared.bend on Word(1n+p)
def Pat.copy() -> Pat:
  Pat.lam1(1n, Pat.bits(Pat.wcon(Pat.var(1n), Pat.call3(0n, 3n, 2n, 0n))))

# f1(8n, 24n, x), for the variable x
def Pat.byte() -> Pat:
  Pat.on{Pat.app1(Pat.app1(Pat.def{1n}, Pat.num(8n)), Pat.num(24n)), 0n}

# t for True{}, and then f for False{}
def Pat.when(t: Pat, f: Pat) -> Pat:
  Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, t, Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, f, Pat.is{Bk.Term.Efq{}}}}}

# f(32n, x, y), where x is the variable 1 and y the variable 0
def Pat.divmod(f: Nat) -> Pat:
  Pat.app2(Pat.on{Pat.app1(Pat.def{f}, Pat.num(32n)), 1n}, Pat.var(0n))

# f1 on the word of a U32, on another U32, and on whether this one is 0
def Pat.unless_zero() -> Pat:
  +u32 = Name.u32()
  +y = {Pat.con1{u32, Pat.var(0n)} : Pat}
  Pat.one{u32, 1n, Bk.Quan.Q1{}, Pat.one{u32, 1n, Bk.Quan.Q2{}, Pat.app1(Pat.app1(Pat.call1(1n, 1n), y), Pat.app1(Pat.def{2n}, y))}}

# U32.divmod.go.shl
def Pat.divmod_shl() -> Pat:
  +u32 = Name.u32()
  Pat.lam{Bk.Quan.Q0{}, 1n, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.one{Name.tuple(), 2n, Bk.Quan.Q1{},
    Pat.let{Bk.Quan.Q2{}, Pat.ann{Pat.con1{u32, Pat.var(0n)}, Pat.is{Bk.Term.Ref{u32}}},
      Pat.app1(Pat.on{Pat.on{Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.var(5n)}, 4n}, 0n}, 3n}, Pat.app1(Pat.call1(2n, 2n), Pat.call2(3n, 0n, 3n)))}}})}

# the constant x
def Pat.lit(x: U32) -> Pat:
  match x:
    case U32{w}:
      Pat.con1{Name.u32(), Pat.is{Pg.Program.word(32n, w)}}

# f2(f1(0, n), m), where f1 is a shift
def Pat.shifted(and: Nat, shr: Nat, n: Nat, m: Nat) -> Pat:
  Pat.app1(Pat.app1(Pat.def{and}, Pat.app1(Pat.call1(shr, 0n), Pat.num(n))), Pat.def{m})

# U32.popcount
def Pat.popcount() -> Pat:
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  Pat.lam{q2, 1n, Pat.let{q2, Pat.app1(Pat.call1(1n, 0n), Pat.shifted(2n, 3n, 1n, 4n)),
    Pat.let{q2, Pat.app1(Pat.app1(Pat.def{5n}, Pat.app1(Pat.call1(2n, 0n), Pat.def{6n})), Pat.shifted(2n, 3n, 2n, 6n)),
      Pat.let{Bk.Quan.Q1{}, Pat.app1(Pat.app1(Pat.def{2n}, Pat.app1(Pat.call1(5n, 0n), Pat.app1(Pat.call1(3n, 0n), Pat.num(4n)))), Pat.def{7n}),
        Pat.app1(Pat.def{8n}, Pat.app1(Pat.app1(Pat.def{3n}, Pat.app1(Pat.call1(9n, 0n), Pat.def{10n})), Pat.num(24n)))}}}}

# U32.log2.go
def Pat.log2_go() -> Pat:
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  bit = Pat.app1(Pat.def{1n}, Pat.app1(Pat.def{5n}, Pat.app1(Pat.app1(Pat.def{6n}, Pat.call2(7n, 2n, 0n)), Pat.def{8n})))
  Pat.nat{q2, Pat.lam{q2, 1n, Pat.lam1(1n, Pat.var(0n))}, Pat.lam{q2, 1n, Pat.lam1(1n,
    Pat.let{q2, Pat.app1(Pat.def{1n}, Pat.on{Pat.app1(Pat.def{2n}, Pat.def{3n}), 2n}),
      Pat.let{q2, Pat.app2(Pat.call1(4n, 0n), bit),
        Pat.app1(Pat.app2(Pat.app2(Pat.def{0n}, Pat.var(4n)), Pat.call2(7n, 3n, 0n)), Pat.call2(9n, 2n, 0n))}})}}

# U32.divmod.go.rec
def Pat.divmod_rec() -> Pat:
  +unit = Pg.Program.name.unit()
  +efq = {Pat.is{Bk.Term.Efq{}} : Pat}
  call = Pat.app1(Pat.app2(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.var(4n)}, 1n}, Pat.var(2n)), Pat.on{Pat.on{Pat.app1(Pat.def{2n}, Pat.num(32n)), 3n}, 0n})
  Pat.lam{Bk.Quan.Q0{}, 1n, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.mat{Name.tuple(), Pat.prj{Pat.lam1(1n, Pat.prj{Pat.prj{Pat.mat{Name.u32(),
    Pat.prj{Pat.lam1(1n, Pat.mat{unit, Pat.mat{unit, call, efq}, efq})}, efq}}})}, efq}}})}

def Name.fl_out_val() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 79, 117, 116, 46, 118, 97, 108])

def Name.fl_out_nan() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 79, 117, 116, 46, 110, 97, 110])

def Name.base_nat_add() -> List<&2, Word(8n)>:
  Name.of([78, 97, 116, 46, 97, 100, 100])

def Name.base_unit() -> List<&2, Word(8n)>:
  Name.of([85, 110, 105, 116])

def Name.fl_dir_nearest() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 68, 105, 114, 46, 110, 101, 97, 114, 101, 115, 116])

def Name.fl_dir_trunc() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 68, 105, 114, 46, 116, 114, 117, 110, 99])

def Name.fl_dir_ceil() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 68, 105, 114, 46, 99, 101, 105, 108])

def Name.fl_dir_floor() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 68, 105, 114, 46, 102, 108, 111, 111, 114])

def Name.fl_real() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 82, 101, 97, 108])

def Name.fl_class_nan() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 67, 108, 97, 115, 115, 46, 110, 97, 110])

def Name.fl_class_inf() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 67, 108, 97, 115, 115, 46, 105, 110, 102])

def Name.fl_class_zero() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 67, 108, 97, 115, 115, 46, 122, 101, 114, 111])

def Name.fl_class_num() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 67, 108, 97, 115, 115, 46, 110, 117, 109])

def Name.fl_class() -> List<&2, Word(8n)>:
  Name.of([87, 97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46, 67, 108, 97, 115, 115])

def Name.base_nat_double() -> List<&2, Word(8n)>:
  Name.of([78, 97, 116, 46, 100, 111, 117, 98, 108, 101])

# the def k, where it is a type
def Pat.ref(k: List<&2, Word(8n)>) -> Pat:
  Pat.is{Bk.Term.Ref{k}}

def Flt.row(f: Flt) -> Row:
  match f:
    case Flt.f32_bits{}:
      Row{[], Pat.prj{Pat.case{Name.u32(), 1n, Bk.Quan.Q1{}, Pat.var(0n), Pat.is{Bk.Term.Efq{}}}}}
    case Flt.lit_2143289344{}:
      Row{[], Pat.lit(2143289344)}
    case Flt.f32_nan{}:
      Row{[Prim.flt{Flt.f32_bits{}}, Prim.flt{Flt.lit_2143289344{}}], Pat.app1(Pat.def{1n}, Pat.def{2n})}
    case Flt.f32_canon_if{}:
      Row{[Prim.flt{Flt.f32_nan{}}], Pat.lam1(1n, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.var(0n), Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.def{1n}, Pat.is{Bk.Term.Efq{}}}}})}
    case Flt.lit_2147483647{}:
      Row{[], Pat.lit(2147483647)}
    case Flt.lit_2139095041{}:
      Row{[], Pat.lit(2139095041)}
    case Flt.f32_canon{}:
      Row{[Prim.flt{Flt.f32_canon_if{}}, Prim.u32_is_lt{}, Prim.u32_and{}, Prim.flt{Flt.lit_2147483647{}}, Prim.flt{Flt.lit_2139095041{}}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.app1(Pat.on{Pat.def{1n}, 0n}, Pat.app1(Pat.app1(Pat.def{2n}, Pat.app1(Pat.app1(Pat.def{3n}, Pat.con1{Name.u32(), Pat.var(0n)}), Pat.def{4n})), Pat.def{5n}))}}
    case Flt.f32_out{}:
      Row{[Prim.flt{Flt.f32_canon{}}, Prim.flt{Flt.f32_nan{}}], Pat.prj{Pat.case{Name.fl_out_val(), 1n, Bk.Quan.Q1{}, Pat.app2(Pat.def{1n}, Pat.var(0n)), Pat.case{Name.fl_out_nan(), 1n, Bk.Quan.Q1{}, Pat.def{2n}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.sd_cat{}:
      Row{[], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q0{}, 1n, Pat.prj{Pat.case{Pg.Program.name.wnil(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.var(0n)), Pat.is{Bk.Term.Efq{}}}}}, Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q0{}, 1n, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wcon(Pat.var(2n), Pat.on{Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{0n}, 4n}, Pat.var(3n)}, 1n}, 0n})), Pat.is{Bk.Term.Efq{}}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.pack_of{}:
      Row{[Prim.flt{Flt.sd_cat{}}], Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.prj{Pat.case{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{1n}, 4n}, Pat.app1(Pat.on{Pat.ref(Name.base_nat_add()), 3n}, Pat.num(1n))}, 1n}, Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{1n}, 3n}, Pat.num(1n)}, 0n}, Pat.wcon(Pat.var(2n), Pat.wnil()))), Pat.is{Bk.Term.Efq{}}}})})}
    case Flt.sd_high{}:
      Row{[], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.var(0n)), Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.on{Pat.on{Pat.on{Pat.def{0n}, 3n}, 2n}, 0n}, Pat.is{Bk.Term.Efq{}}}}), Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.sd_split{}:
      Row{[Prim.word_low{}, Prim.flt{Flt.sd_high{}}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.con2{Name.tuple(), Pat.on{Pat.on{Pat.on{Pat.def{1n}, 2n}, 1n}, 0n}, Pat.on{Pat.on{Pat.on{Pat.def{2n}, 2n}, 1n}, 0n}}}}
    case Flt.pack{}:
      Row{[Prim.flt{Flt.pack_of{}}, Prim.flt{Flt.sd_split{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(2n, Pat.app1(Pat.on{Pat.app2(Pat.on{Pat.def{1n}, 3n}, Pat.var(2n)), 1n}, Pat.app2(Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(3n)), Pat.var(2n)), Pat.var(0n))))}}
    case Flt.inf{}:
      Row{[Prim.flt{Flt.pack{}}, Prim.flt{Flt.sd_cat{}}, Prim.word_zero{}, Prim.word_not{}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.app1(Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(2n)), Pat.var(1n)), 0n}, Pat.app1(Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{2n}, 2n}, Pat.var(1n)}, Pat.on{Pat.def{3n}, 2n}), Pat.app1(Pat.on{Pat.def{4n}, 1n}, Pat.on{Pat.def{3n}, 1n}))))}}
    case Flt.zero{}:
      Row{[Prim.flt{Flt.pack{}}, Prim.word_zero{}, Prim.nat_add{}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.app1(Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(2n)), Pat.var(1n)), 0n}, Pat.app1(Pat.def{2n}, Pat.on{Pat.on{Pat.def{3n}, 2n}, 1n})))}}
    case Flt.round_if{}:
      Row{[], Pat.lam{Bk.Quan.Q0{}, 2n, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.var(1n)), Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.app1(Pat.var(0n), Pat.con0(Name.base_unit()))), Pat.is{Bk.Term.Efq{}}}}}}}
    case Flt.sd_is_zero{}:
      Row{[Prim.cmp_is_eq{}, Prim.word_cmp{}, Prim.word_zero{}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.app1(Pat.def{1n}, Pat.app1(Pat.on{Pat.on{Pat.def{2n}, 1n}, 0n}, Pat.on{Pat.def{3n}, 1n})))}}
    case Flt.lit_2{}:
      Row{[], Pat.lit(2)}
    case Flt.lit_65536{}:
      Row{[], Pat.lit(65536)}
    case Flt.offset{}:
      Row{[Prim.flt{Flt.lit_65536{}}], Pat.def{1n}}
    case Flt.bias{}:
      Row{[Prim.u32_sub{}, Prim.u32_shln{}, Prim.u32_lit1{}, Prim.nat_sub{}], Pat.lam1(1n, Pat.app1(Pat.app1(Pat.def{1n}, Pat.app1(Pat.app1(Pat.def{2n}, Pat.def{3n}), Pat.app1(Pat.on{Pat.def{4n}, 0n}, Pat.num(1n)))), Pat.def{3n}))}
    case Flt.emin{}:
      Row{[Prim.u32_sub{}, Prim.u32_add{}, Prim.flt{Flt.offset{}}, Prim.u32_lit1{}, Prim.flt{Flt.bias{}}], Pat.lam1(1n, Pat.app1(Pat.app1(Pat.def{1n}, Pat.app1(Pat.app1(Pat.def{2n}, Pat.def{3n}), Pat.def{4n})), Pat.on{Pat.def{5n}, 0n}))}
    case Flt.sd_resize{}:
      Row{[Prim.word_zero{}], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wnil()), Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.app1(Pat.def{1n}, Pat.succ(Pat.var(1n)))), Pat.is{Bk.Term.Efq{}}}}}, Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wnil()), Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.wcon(Pat.var(1n), Pat.on{Pat.on{Pat.on{Pat.def{0n}, 3n}, 2n}, 0n}), Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.dir_is_up{}:
      Row{[Prim.bool_and{}, Prim.bool_or{}, Prim.bool_not{}], Pat.prj{Pat.case{Name.fl_dir_nearest(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.app1(Pat.on{Pat.def{1n}, 1n}, Pat.on{Pat.on{Pat.def{2n}, 2n}, 0n}))}), Pat.case{Name.fl_dir_trunc(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.con0(Pg.Program.name.false()))}), Pat.case{Name.fl_dir_ceil(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.app1(Pat.app1(Pat.def{1n}, Pat.on{Pat.def{3n}, 3n}), Pat.on{Pat.on{Pat.def{2n}, 2n}, 1n}))}), Pat.case{Name.fl_dir_floor(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.app1(Pat.on{Pat.def{1n}, 3n}, Pat.on{Pat.on{Pat.def{2n}, 2n}, 1n}))}), Pat.is{Bk.Term.Efq{}}}}}}}}
    case Flt.round_field{}:
      Row{[Prim.flt{Flt.inf{}}, Prim.flt{Flt.pack{}}, Prim.flt{Flt.sd_cat{}}, Prim.flt{Flt.sd_resize{}}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(4n)), Pat.var(3n)), 2n}), Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.prj{Pat.case{Name.u32(), 1n, Bk.Quan.Q1{}, Pat.app1(Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(4n)), Pat.var(3n)), 2n}, Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{3n}, 4n}, Pat.var(3n)}, 1n}, Pat.on{Pat.on{Pat.app1(Pat.def{4n}, Pat.num(32n)), 3n}, 0n})), Pat.is{Bk.Term.Efq{}}}}), Pat.is{Bk.Term.Efq{}}}}}}}
    case Flt.inf_field{}:
      Row{[Prim.u32_sub{}, Prim.u32_shln{}, Prim.u32_lit1{}], Pat.lam1(1n, Pat.app1(Pat.app1(Pat.def{1n}, Pat.on{Pat.app1(Pat.def{2n}, Pat.def{3n}), 0n}), Pat.def{3n}))}
    case Flt.round_bits{}:
      Row{[Prim.u32_add{}, Prim.flt{Flt.sd_resize{}}, Prim.flt{Flt.round_field{}}, Prim.u32_is_ge{}, Prim.flt{Flt.inf_field{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.prj{Pat.case{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.on{Pat.def{1n}, 0n}, Pat.con1{Name.u32(), Pat.on{Pat.app1(Pat.app1(Pat.def{2n}, Pat.num(2n)), Pat.num(32n)), 1n}}), Pat.on{Pat.on{Pat.app1(Pat.on{Pat.app2(Pat.app2(Pat.def{3n}, Pat.var(6n)), Pat.var(5n)), 4n}, Pat.app1(Pat.on{Pat.def{4n}, 0n}, Pat.on{Pat.def{5n}, 5n})), 3n}, 0n}}), Pat.is{Bk.Term.Efq{}}}})}}
    case Flt.round_up{}:
      Row{[Prim.flt{Flt.sd_resize{}}, Prim.nat_add{}, Prim.flt{Flt.dir_is_up{}}, Prim.flt{Flt.round_bits{}}, Prim.flt{Flt.sd_split{}}, Prim.bool_pick{}, Prim.word_inc{}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.prj{Pat.mat{Pg.Program.name.wcon(), Pat.prj{Pat.lam1(1n, Pat.prj{Pat.prj{Pat.mat{Pg.Program.name.wcon(), Pat.prj{Pat.lam1(1n, Pat.prj{Pat.prj{Pat.mat{Pg.Program.name.wcon(), Pat.prj{Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.lam1(1n, Pat.mat{Pg.Program.name.unit(), Pat.mat{Pg.Program.name.unit(), Pat.mat{Pg.Program.name.unit(), Pat.lam1(1n, Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.app1(Pat.app1(Pat.def{1n}, Pat.succ(Pat.var(7n))), Pat.app1(Pat.on{Pat.def{2n}, 7n}, Pat.num(2n))), Pat.wcon(Pat.var(2n), Pat.var(1n))), Pat.let{Bk.Quan.Q2{}, Pat.on{Pat.app2(Pat.app2(Pat.on{Pat.app1(Pat.def{3n}, Pat.con0(Name.fl_dir_nearest())), 6n}, Pat.var(5n)), Pat.var(4n)), 3n}, Pat.on{Pat.app1(Pat.on{Pat.app2(Pat.app2(Pat.def{4n}, Pat.var(9n)), Pat.var(8n)), 7n}, Pat.app2(Pat.app2(Pat.app2(Pat.def{5n}, Pat.var(9n)), Pat.num(2n)), Pat.on{Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{6n}, Pat.app1(Pat.ref(Name.word()), Pat.app1(Pat.on{Pat.ref(Name.base_nat_add()), 9n}, Pat.num(2n)))}, 0n}, Pat.on{Pat.app1(Pat.def{7n}, Pat.app1(Pat.on{Pat.def{2n}, 9n}, Pat.num(2n))), 1n}), 1n})), 2n}}}), Pat.is{Bk.Term.Efq{}}}, Pat.is{Bk.Term.Efq{}}}, Pat.is{Bk.Term.Efq{}}})}}}, Pat.is{Bk.Term.Efq{}}}}})}, Pat.is{Bk.Term.Efq{}}}}})}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.jam{}:
      Row{[Prim.bool_or{}], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wnil(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wnil()), Pat.is{Bk.Term.Efq{}}}}, Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wcon(Pat.on{Pat.on{Pat.def{1n}, 2n}, 0n}, Pat.var(1n))), Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.shr_jam_step{}:
      Row{[Prim.flt{Flt.jam{}}, Prim.word_shr_pad{}], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wnil(), 0n, Bk.Quan.Q1{}, Pat.wnil(), Pat.is{Bk.Term.Efq{}}}}, Pat.case{Name.succ(), 1n, Bk.Quan.Q2{}, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.on{Pat.app1(Pat.app1(Pat.def{1n}, Pat.succ(Pat.var(2n))), Pat.on{Pat.on{Pat.def{2n}, 2n}, 0n}), 1n}, Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.shr_jam{}:
      Row{[Prim.flt{Flt.shr_jam_step{}}], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.var(0n))}, Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.app1(Pat.app2(Pat.on{Pat.def{0n}, 2n}, Pat.var(1n)), Pat.on{Pat.app2(Pat.def{1n}, Pat.var(1n)), 0n}))}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.lit_3{}:
      Row{[], Pat.lit(3)}
    case Flt.round_final{}:
      Row{[Prim.u32_add{}, Prim.u32_from_nat{}, Prim.flt{Flt.lit_2{}}, Prim.flt{Flt.emin{}}, Prim.u32_max{}, Prim.flt{Flt.round_up{}}, Prim.flt{Flt.shr_jam{}}, Prim.u32_to_nat{}, Prim.u32_min{}, Prim.u32_sub{}, Prim.flt{Flt.lit_3{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(3n, Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.app1(Pat.def{1n}, Pat.app1(Pat.on{Pat.def{1n}, 0n}, Pat.on{Pat.def{2n}, 4n})), Pat.def{3n}), Pat.let{Bk.Quan.Q2{}, Pat.on{Pat.def{4n}, 4n}, Pat.let{Bk.Quan.Q2{}, Pat.on{Pat.on{Pat.def{5n}, 1n}, 0n}, Pat.app1(Pat.app1(Pat.app2(Pat.app2(Pat.app2(Pat.def{6n}, Pat.var(7n)), Pat.var(6n)), Pat.var(5n)), Pat.on{Pat.app2(Pat.app1(Pat.def{7n}, Pat.app1(Pat.def{8n}, Pat.app1(Pat.app1(Pat.def{9n}, Pat.on{Pat.on{Pat.def{10n}, 0n}, 2n}), Pat.app1(Pat.app1(Pat.def{1n}, Pat.on{Pat.def{2n}, 7n}), Pat.def{11n})))), Pat.succ(Pat.succ(Pat.succ(Pat.var(7n))))), 4n}), Pat.on{Pat.on{Pat.def{10n}, 0n}, 1n})}}})}}
    case Flt.round_wide{}:
      Row{[Prim.flt{Flt.round_final{}}, Prim.flt{Flt.sd_resize{}}, Prim.nat_add{}, Prim.flt{Flt.shr_jam{}}, Prim.u32_add{}, Prim.u32_from_nat{}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.app1(Pat.app1(Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(5n)), Pat.var(4n)), 2n}, Pat.app1(Pat.app1(Pat.app1(Pat.def{2n}, Pat.app1(Pat.on{Pat.def{3n}, 3n}, Pat.app1(Pat.on{Pat.def{3n}, 5n}, Pat.num(3n)))), Pat.succ(Pat.succ(Pat.succ(Pat.var(5n))))), Pat.on{Pat.app2(Pat.on{Pat.def{4n}, 3n}, Pat.app1(Pat.on{Pat.def{3n}, 3n}, Pat.app1(Pat.on{Pat.def{3n}, 5n}, Pat.num(3n)))), 1n})), Pat.app1(Pat.on{Pat.def{5n}, 0n}, Pat.on{Pat.def{6n}, 3n})), Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.normalize_if{}:
      Row{[], Pat.lam{Bk.Quan.Q0{}, 1n, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.var(1n)), Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.app1(Pat.var(0n), Pat.con0(Name.base_unit()))), Pat.is{Bk.Term.Efq{}}}}}}}
    case Flt.sd_msb_go{}:
      Row{[], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.prj{Pat.case{Pg.Program.name.wnil(), 0n, Bk.Quan.Q1{}, Pat.var(0n), Pat.is{Bk.Term.Efq{}}}}), Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.on{Pat.on{Pat.on{Pat.def{0n}, 3n}, 1n}, 0n}, Pat.is{Bk.Term.Efq{}}}}), Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.sd_msb{}:
      Row{[Prim.flt{Flt.sd_msb_go{}}], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wnil(), 0n, Bk.Quan.Q1{}, Pat.con0(Pg.Program.name.false()), Pat.is{Bk.Term.Efq{}}}}, Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.on{Pat.on{Pat.on{Pat.def{1n}, 2n}, 1n}, 0n}, Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.normalize{}:
      Row{[Prim.flt{Flt.normalize_if{}}, Prim.flt{Flt.sd_msb{}}, Prim.word_shl{}, Prim.u32_sub{}, Prim.u32_lit1{}], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 4n, Pat.con3(Name.fl_real(), Pat.var(2n), Pat.var(1n), Pat.var(0n))}, Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 4n, Pat.app1(Pat.app1(Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.var(3n)}, Pat.on{Pat.on{Pat.def{2n}, 3n}, 1n}), Pat.con3(Name.fl_real(), Pat.var(2n), Pat.var(1n), Pat.var(0n))), Pat.lam1(1n, Pat.app2(Pat.app2(Pat.app2(Pat.app2(Pat.on{Pat.def{0n}, 5n}, Pat.var(4n)), Pat.var(3n)), Pat.on{Pat.on{Pat.def{3n}, 4n}, 2n}), Pat.app1(Pat.on{Pat.def{4n}, 1n}, Pat.def{5n}))))}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.round{}:
      Row{[Prim.flt{Flt.round_if{}}, Prim.flt{Flt.sd_is_zero{}}, Prim.flt{Flt.zero{}}, Prim.flt{Flt.round_wide{}}, Prim.flt{Flt.normalize{}}, Prim.nat_add{}, Prim.flt{Flt.sd_resize{}}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.prj{Pat.mat{Name.fl_real(), Pat.prj{Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.lam1(1n, Pat.mat{Pg.Program.name.unit(), Pat.app1(Pat.app1(Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.var(5n)}, Pat.var(4n)}, Pat.on{Pat.app2(Pat.def{2n}, Pat.var(3n)), 1n}), Pat.on{Pat.app2(Pat.app2(Pat.def{3n}, Pat.var(5n)), Pat.var(4n)), 2n}), Pat.lam1(1n, Pat.app1(Pat.app2(Pat.app2(Pat.app2(Pat.def{4n}, Pat.var(6n)), Pat.var(5n)), Pat.var(4n)), Pat.app2(Pat.app2(Pat.app2(Pat.app2(Pat.app1(Pat.def{5n}, Pat.app1(Pat.on{Pat.def{6n}, 4n}, Pat.app1(Pat.on{Pat.def{6n}, 6n}, Pat.num(3n)))), Pat.app1(Pat.on{Pat.def{6n}, 4n}, Pat.app1(Pat.on{Pat.def{6n}, 6n}, Pat.num(3n)))), Pat.var(3n)), Pat.on{Pat.app1(Pat.on{Pat.def{7n}, 4n}, Pat.app1(Pat.on{Pat.def{6n}, 4n}, Pat.app1(Pat.on{Pat.def{6n}, 6n}, Pat.num(3n)))), 2n}), Pat.var(1n))))), Pat.is{Bk.Term.Efq{}}})}}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.class_round{}:
      Row{[Prim.bool_not{}, Prim.flt{Flt.inf{}}, Prim.flt{Flt.zero{}}, Prim.flt{Flt.round{}}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_out_nan(), Pat.on{Pat.def{1n}, 0n}}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_out_val(), Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(3n)), Pat.var(2n)), 0n}}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_out_val(), Pat.on{Pat.app2(Pat.app2(Pat.def{3n}, Pat.var(3n)), Pat.var(2n)), 0n}}, Pat.case{Name.fl_class_num(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_out_val(), Pat.on{Pat.app2(Pat.app2(Pat.app2(Pat.def{4n}, Pat.var(3n)), Pat.var(2n)), Pat.var(1n)), 0n}}, Pat.is{Bk.Term.Efq{}}}}}}}}}
    case Flt.real_resize{}:
      Row{[Prim.flt{Flt.sd_resize{}}], Pat.lam1(1n, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.con3(Name.fl_real(), Pat.var(3n), Pat.on{Pat.on{Pat.on{Pat.def{1n}, 4n}, 0n}, 2n}, Pat.var(1n))}, Pat.is{Bk.Term.Efq{}}}})}
    case Flt.sum_diff{}:
      Row{[Prim.word_sub{}, Prim.word_zero{}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Name.gt(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.con3(Name.fl_real(), Pat.var(4n), Pat.on{Pat.on{Pat.app1(Pat.def{1n}, Pat.succ(Pat.var(5n))), 2n}, 1n}, Pat.var(0n)))}), Pat.case{Name.lt(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.con3(Name.fl_real(), Pat.var(3n), Pat.on{Pat.on{Pat.app1(Pat.def{1n}, Pat.succ(Pat.var(5n))), 1n}, 2n}, Pat.var(0n)))}), Pat.case{Name.eq(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.con3(Name.fl_real(), Pat.con0(Pg.Program.name.false()), Pat.app1(Pat.def{2n}, Pat.succ(Pat.var(5n))), Pat.var(0n)))}), Pat.is{Bk.Term.Efq{}}}}}}}}
    case Flt.sum_signed{}:
      Row{[Prim.word_add{}, Prim.flt{Flt.sum_diff{}}, Prim.word_cmp{}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.con3(Name.fl_real(), Pat.var(4n), Pat.on{Pat.on{Pat.app1(Pat.def{1n}, Pat.succ(Pat.var(5n))), 2n}, 1n}, Pat.var(0n)))})}, Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.on{Pat.app2(Pat.app2(Pat.on{Pat.on{Pat.app1(Pat.app2(Pat.def{2n}, Pat.var(5n)), Pat.on{Pat.on{Pat.app1(Pat.def{3n}, Pat.succ(Pat.var(5n))), 2n}, 1n}), 4n}, 3n}, Pat.var(2n)), Pat.var(1n)), 0n})})}, Pat.is{Bk.Term.Efq{}}}}}}}
    case Flt.sum_align{}:
      Row{[Prim.flt{Flt.sum_signed{}}, Prim.bool_xor{}, Prim.flt{Flt.sd_resize{}}, Prim.flt{Flt.shr_jam{}}, Prim.u32_to_nat{}, Prim.u32_min{}, Prim.u32_sub{}, Prim.u32_from_nat{}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(2n, Pat.on{Pat.app2(Pat.app2(Pat.on{Pat.app2(Pat.app1(Pat.app2(Pat.def{1n}, Pat.var(6n)), Pat.on{Pat.on{Pat.def{2n}, 5n}, 2n}), Pat.var(5n)), 2n}, Pat.on{Pat.app1(Pat.on{Pat.def{3n}, 6n}, Pat.succ(Pat.var(6n))), 4n}), Pat.app1(Pat.app2(Pat.app1(Pat.def{4n}, Pat.app1(Pat.def{5n}, Pat.app1(Pat.app1(Pat.def{6n}, Pat.on{Pat.on{Pat.def{7n}, 3n}, 0n}), Pat.app1(Pat.def{8n}, Pat.succ(Pat.var(6n)))))), Pat.succ(Pat.var(6n))), Pat.on{Pat.app1(Pat.on{Pat.def{3n}, 6n}, Pat.succ(Pat.var(6n))), 1n})), 3n})})}}
    case Flt.sum_of{}:
      Row{[Prim.bool_pick{}, Prim.u32_is_ge{}, Prim.flt{Flt.sum_align{}}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q2{}, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q2{}, Pat.app1(Pat.app1(Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.app{Bk.Quan.Q0{}, Pat.ref(Name.fl_real()), Pat.succ(Pat.var(6n))}}, Pat.on{Pat.on{Pat.def{2n}, 3n}, 0n}), Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.on{Pat.app2(Pat.app2(Pat.def{3n}, Pat.var(6n)), Pat.var(5n)), 4n}, Pat.var(3n)), Pat.var(2n)), 1n}, 0n}), Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.on{Pat.app2(Pat.app2(Pat.def{3n}, Pat.var(6n)), Pat.var(2n)), 1n}, Pat.var(0n)), Pat.var(5n)), 4n}, 3n}), Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.sum{}:
      Row{[Prim.flt{Flt.sum_of{}}, Prim.flt{Flt.normalize{}}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.app1(Pat.app1(Pat.app2(Pat.def{1n}, Pat.var(6n)), Pat.app2(Pat.app2(Pat.app2(Pat.app2(Pat.on{Pat.def{2n}, 6n}, Pat.var(6n)), Pat.var(5n)), Pat.var(4n)), Pat.var(3n))), Pat.app2(Pat.app2(Pat.app2(Pat.app2(Pat.on{Pat.def{2n}, 6n}, Pat.var(6n)), Pat.var(2n)), Pat.var(1n)), Pat.var(0n))), Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.add_class{}:
      Row{[Prim.bool_and{}, Prim.bool_pick{}, Prim.bool_xor{}, Prim.flt{Flt.real_resize{}}, Prim.nat_add{}, Prim.flt{Flt.sum{}}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q2{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.on{Pat.on{Pat.def{1n}, 1n}, 0n}}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(1n)}, Pat.lam1(2n, Pat.con1{Name.fl_class_nan(), Pat.var(2n)})}}}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q2{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.app1(Pat.app1(Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.def{2n}, Pat.app{Bk.Quan.Q0{}, Pat.ref(Name.fl_class()), Pat.succ(Pat.app1(Pat.on{Pat.ref(Name.base_nat_add()), 2n}, Pat.num(3n)))}}, Pat.on{Pat.on{Pat.def{3n}, 1n}, 0n}), Pat.con1{Name.fl_class_nan(), Pat.con0(Pg.Program.name.true())}), Pat.con1{Name.fl_class_inf(), Pat.var(1n)}), Pat.lam1(2n, Pat.con1{Name.fl_class_inf(), Pat.var(2n)})}}}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_inf(), Pat.var(0n)}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_zero(), Pat.on{Pat.on{Pat.def{1n}, 1n}, 0n}}, Pat.case{Name.fl_class_num(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_num(), Pat.app2(Pat.on{Pat.on{Pat.def{4n}, 2n}, 0n}, Pat.succ(Pat.app1(Pat.on{Pat.def{5n}, 2n}, Pat.num(3n))))}, Pat.is{Bk.Term.Efq{}}}}}}}, Pat.case{Name.fl_class_num(), 1n, Bk.Quan.Q2{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_inf(), Pat.var(0n)}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_num(), Pat.app2(Pat.on{Pat.on{Pat.def{4n}, 2n}, 1n}, Pat.succ(Pat.app1(Pat.on{Pat.def{5n}, 2n}, Pat.num(3n))))}, Pat.case{Name.fl_class_num(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_num(), Pat.app1(Pat.app1(Pat.app2(Pat.def{6n}, Pat.app1(Pat.on{Pat.def{5n}, 2n}, Pat.num(3n))), Pat.app2(Pat.on{Pat.on{Pat.def{4n}, 2n}, 1n}, Pat.app1(Pat.on{Pat.def{5n}, 2n}, Pat.num(3n)))), Pat.app2(Pat.on{Pat.on{Pat.def{4n}, 2n}, 0n}, Pat.app1(Pat.on{Pat.def{5n}, 2n}, Pat.num(3n))))}, Pat.is{Bk.Term.Efq{}}}}}}}, Pat.is{Bk.Term.Efq{}}}}}}}}}
    case Flt.sd_push{}:
      Row{[], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.wcon(Pat.var(1n), Pat.wnil())), Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.wcon(Pat.var(1n), Pat.on{Pat.on{Pat.on{Pat.def{0n}, 3n}, 2n}, 0n}), Pat.is{Bk.Term.Efq{}}}}), Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.sd_top{}:
      Row{[Prim.flt{Flt.sd_push{}}, Prim.word_zero{}], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.wnil(), Pat.case{Name.succ(), 1n, Bk.Quan.Q2{}, Pat.app1(Pat.app1(Pat.on{Pat.def{1n}, 0n}, Pat.con0(Pg.Program.name.true())), Pat.on{Pat.def{2n}, 0n}), Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.classify_of{}:
      Row{[Prim.cmp_is_eq{}, Prim.word_cmp{}, Prim.flt{Flt.sd_top{}}, Prim.flt{Flt.sd_cat{}}, Prim.u32_sub{}, Prim.flt{Flt.emin{}}, Prim.u32_from_nat{}, Prim.u32_add{}, Prim.flt{Flt.sd_resize{}}, Prim.u32_lit1{}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.con1{Name.fl_class_inf(), Pat.var(2n)})}), Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.con1{Name.fl_class_nan(), Pat.app1(Pat.def{1n}, Pat.app1(Pat.on{Pat.on{Pat.def{2n}, 5n}, 1n}, Pat.app2(Pat.def{3n}, Pat.var(5n))))})}), Pat.is{Bk.Term.Efq{}}}}}), Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.con1{Name.fl_class_zero(), Pat.var(2n)})}), Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.con1{Name.fl_class_num(), Pat.con3(Name.fl_real(), Pat.var(2n), Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{4n}, 4n}, Pat.num(1n)}, 1n}, Pat.wcon(Pat.con0(Pg.Program.name.false()), Pat.wnil())), Pat.app1(Pat.app1(Pat.def{5n}, Pat.on{Pat.def{6n}, 3n}), Pat.on{Pat.def{7n}, 4n}))})}), Pat.is{Bk.Term.Efq{}}}}}, Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.con1{Name.fl_class_num(), Pat.con3(Name.fl_real(), Pat.var(2n), Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{4n}, 5n}, Pat.num(1n)}, 1n}, Pat.wcon(Pat.con0(Pg.Program.name.true()), Pat.wnil())), Pat.app1(Pat.app1(Pat.def{5n}, Pat.app1(Pat.app1(Pat.def{8n}, Pat.app1(Pat.app1(Pat.def{5n}, Pat.on{Pat.def{6n}, 4n}), Pat.on{Pat.def{7n}, 5n})), Pat.con1{Name.u32(), Pat.on{Pat.app1(Pat.on{Pat.def{9n}, 4n}, Pat.num(32n)), 0n}})), Pat.def{10n}))})}), Pat.is{Bk.Term.Efq{}}}}}, Pat.is{Bk.Term.Efq{}}}}}}}
    case Flt.sd_is_ones{}:
      Row{[Prim.cmp_is_eq{}, Prim.word_cmp{}, Prim.word_not{}, Prim.word_zero{}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.app1(Pat.def{1n}, Pat.app1(Pat.on{Pat.on{Pat.def{2n}, 1n}, 0n}, Pat.app1(Pat.on{Pat.def{3n}, 1n}, Pat.on{Pat.def{4n}, 1n}))))}}
    case Flt.classify_mag{}:
      Row{[Prim.flt{Flt.classify_of{}}, Prim.flt{Flt.sd_is_ones{}}, Prim.flt{Flt.sd_is_zero{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.prj{Pat.case{Name.tuple(), 2n, Bk.Quan.Q2{}, Pat.on{Pat.app2(Pat.on{Pat.app1(Pat.app1(Pat.app1(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(4n)), Pat.var(3n)), Pat.on{Pat.app2(Pat.def{2n}, Pat.var(3n)), 0n}), Pat.on{Pat.app2(Pat.def{3n}, Pat.var(3n)), 0n}), Pat.on{Pat.app2(Pat.def{3n}, Pat.var(4n)), 1n}), 2n}, Pat.var(1n)), 0n}, Pat.is{Bk.Term.Efq{}}}})}}
    case Flt.classify_sign{}:
      Row{[Prim.flt{Flt.classify_mag{}}, Prim.flt{Flt.sd_split{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.prj{Pat.case{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.app1(Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(3n)), Pat.var(2n)), 1n}, Pat.app2(Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(3n)), Pat.var(2n)), Pat.var(0n))), Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.unpack_sign{}:
      Row{[Prim.flt{Flt.sd_cat{}}], Pat.lam1(1n, Pat.lam{Bk.Quan.Q0{}, 1n, Pat.lam1(1n, Pat.prj{Pat.mat{Name.tuple(), Pat.prj{Pat.lam1(1n, Pat.prj{Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.mat{Pg.Program.name.unit(), Pat.con2{Name.tuple(), Pat.var(1n), Pat.on{Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{1n}, 5n}, Pat.var(4n)}, 3n}, 2n}}, Pat.is{Bk.Term.Efq{}}}, Pat.is{Bk.Term.Efq{}}}}})}, Pat.is{Bk.Term.Efq{}}}})})}
    case Flt.unpack_of{}:
      Row{[Prim.flt{Flt.unpack_sign{}}, Prim.flt{Flt.sd_split{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.prj{Pat.case{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{1n}, 3n}, Pat.var(2n)}, 1n}, Pat.app2(Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(2n)), Pat.num(1n)), Pat.var(0n))), Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.unpack{}:
      Row{[Prim.flt{Flt.unpack_of{}}, Prim.flt{Flt.sd_split{}}, Prim.nat_add{}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.app1(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(2n)), Pat.var(1n)), Pat.app2(Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(2n)), Pat.app1(Pat.on{Pat.def{3n}, 1n}, Pat.num(1n))), Pat.var(0n))))}}
    case Flt.classify{}:
      Row{[Prim.flt{Flt.classify_sign{}}, Prim.flt{Flt.unpack{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.app1(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(2n)), Pat.var(1n)), Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(2n)), Pat.var(1n)), 0n}))}}
    case Flt.add{}:
      Row{[Prim.flt{Flt.class_round{}}, Prim.nat_add{}, Prim.flt{Flt.add_class{}}, Prim.flt{Flt.classify{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(2n, Pat.app1(Pat.app2(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(3n)), Pat.var(2n)), Pat.succ(Pat.app1(Pat.app1(Pat.def{2n}, Pat.app1(Pat.on{Pat.def{2n}, 3n}, Pat.num(1n))), Pat.num(3n)))), Pat.app1(Pat.app1(Pat.app2(Pat.def{3n}, Pat.app1(Pat.on{Pat.def{2n}, 3n}, Pat.num(1n))), Pat.on{Pat.app2(Pat.app2(Pat.def{4n}, Pat.var(3n)), Pat.var(2n)), 1n}), Pat.on{Pat.app2(Pat.app2(Pat.def{4n}, Pat.var(3n)), Pat.var(2n)), 0n})))}}
    case Flt.f32_add{}:
      Row{[Prim.flt{Flt.f32_out{}}, Prim.flt{Flt.add{}}], Pat.lam1(2n, Pat.app1(Pat.def{1n}, Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.num(23n)), Pat.num(8n)), 1n}, 0n}))}
    case Flt.with_sign{}:
      Row{[Prim.flt{Flt.pack{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.prj{Pat.case{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(4n)), Pat.var(3n)), 0n}, 1n}), Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.width{}:
      Row{[Prim.nat_add{}], Pat.lam1(2n, Pat.app1(Pat.on{Pat.def{1n}, 1n}, Pat.app1(Pat.on{Pat.def{1n}, 0n}, Pat.num(1n))))}
    case Flt.neg{}:
      Row{[Prim.flt{Flt.with_sign{}}, Prim.flt{Flt.unpack{}}, Prim.bool_not{}, Prim.flt{Flt.sd_msb{}}, Prim.flt{Flt.width{}}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.app1(Pat.app1(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(2n)), Pat.var(1n)), Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(2n)), Pat.var(1n)), 0n}), Pat.app1(Pat.def{3n}, Pat.on{Pat.app1(Pat.def{4n}, Pat.on{Pat.on{Pat.def{5n}, 2n}, 1n}), 0n}))}}
    case Flt.sub{}:
      Row{[Prim.flt{Flt.add{}}, Prim.flt{Flt.neg{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(2n, Pat.app1(Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(3n)), Pat.var(2n)), 1n}, Pat.app2(Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(3n)), Pat.var(2n)), Pat.var(0n))))}}
    case Flt.f32_sub{}:
      Row{[Prim.flt{Flt.f32_out{}}, Prim.flt{Flt.sub{}}], Pat.lam1(2n, Pat.app1(Pat.def{1n}, Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.num(23n)), Pat.num(8n)), 1n}, 0n}))}
    case Flt.real_mul{}:
      Row{[Prim.word_mul{}, Prim.nat_double{}, Prim.flt{Flt.sd_resize{}}, Prim.u32_sub{}, Prim.u32_add{}, Prim.flt{Flt.offset{}}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.con3(Name.fl_real(), Pat.var(6n), Pat.app1(Pat.app1(Pat.app2(Pat.def{1n}, Pat.on{Pat.def{2n}, 7n}), Pat.on{Pat.app1(Pat.on{Pat.def{3n}, 7n}, Pat.on{Pat.def{2n}, 7n}), 4n}), Pat.on{Pat.app1(Pat.on{Pat.def{3n}, 7n}, Pat.on{Pat.def{2n}, 7n}), 1n}), Pat.app1(Pat.app1(Pat.def{4n}, Pat.on{Pat.on{Pat.def{5n}, 3n}, 0n}), Pat.def{6n})), Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}})}}
    case Flt.mul_of{}:
      Row{[Prim.bool_and{}, Prim.flt{Flt.real_mul{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q2{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.on{Pat.on{Pat.def{1n}, 1n}, 0n}}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(1n)}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(1n)}, Pat.lam1(2n, Pat.con1{Name.fl_class_nan(), Pat.var(2n)})}}}}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.con0(Pg.Program.name.true())}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_inf(), Pat.var(2n)}, Pat.lam1(2n, Pat.con1{Name.fl_class_inf(), Pat.var(3n)})}}}}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.con0(Pg.Program.name.true())}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_zero(), Pat.var(2n)}, Pat.lam1(2n, Pat.con1{Name.fl_class_zero(), Pat.var(3n)})}}}}, Pat.case{Name.fl_class_num(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_inf(), Pat.var(2n)}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_zero(), Pat.var(2n)}, Pat.case{Name.fl_class_num(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_num(), Pat.on{Pat.on{Pat.on{Pat.app2(Pat.def{2n}, Pat.var(3n)), 2n}, 1n}, 0n}}, Pat.is{Bk.Term.Efq{}}}}}}}, Pat.is{Bk.Term.Efq{}}}}}}}}}
    case Flt.class_sign{}:
      Row{[], Pat.lam{Bk.Quan.Q0{}, 1n, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con0(Pg.Program.name.false()), Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.var(0n), Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.var(0n), Pat.mat{Name.fl_class_num(), Pat.prj{Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.mat{Pg.Program.name.unit(), Pat.var(2n), Pat.is{Bk.Term.Efq{}}}, Pat.is{Bk.Term.Efq{}}}}}, Pat.is{Bk.Term.Efq{}}}}}}}}}
    case Flt.mul_class{}:
      Row{[Prim.flt{Flt.mul_of{}}, Prim.bool_xor{}, Prim.flt{Flt.class_sign{}}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(2n)), Pat.app1(Pat.app1(Pat.def{2n}, Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{3n}, Pat.var(2n)}, 1n}), Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{3n}, Pat.var(2n)}, 0n})), 1n}, 0n}}}
    case Flt.mul{}:
      Row{[Prim.flt{Flt.class_round{}}, Prim.nat_double{}, Prim.nat_add{}, Prim.flt{Flt.mul_class{}}, Prim.flt{Flt.classify{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(2n, Pat.app1(Pat.app2(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(3n)), Pat.var(2n)), Pat.app1(Pat.def{2n}, Pat.app1(Pat.on{Pat.def{3n}, 3n}, Pat.num(1n)))), Pat.app2(Pat.app2(Pat.app2(Pat.def{4n}, Pat.app1(Pat.on{Pat.def{3n}, 3n}, Pat.num(1n))), Pat.on{Pat.app2(Pat.app2(Pat.def{5n}, Pat.var(3n)), Pat.var(2n)), 1n}), Pat.on{Pat.app2(Pat.app2(Pat.def{5n}, Pat.var(3n)), Pat.var(2n)), 0n})))}}
    case Flt.f32_mul{}:
      Row{[Prim.flt{Flt.f32_out{}}, Prim.flt{Flt.mul{}}], Pat.lam1(2n, Pat.app1(Pat.def{1n}, Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.num(23n)), Pat.num(8n)), 1n}, 0n}))}
    case Flt.real_div_of{}:
      Row{[Prim.flt{Flt.jam{}}, Prim.bool_not{}, Prim.flt{Flt.sd_is_zero{}}], Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.prj{Pat.case{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.con3(Name.fl_real(), Pat.var(3n), Pat.app1(Pat.on{Pat.on{Pat.def{1n}, 5n}, 2n}, Pat.app1(Pat.def{2n}, Pat.on{Pat.app2(Pat.def{3n}, Pat.var(4n)), 1n})), Pat.var(0n))), Pat.is{Bk.Term.Efq{}}}})})}
    case Flt.sd_divmod_fin{}:
      Row{[Prim.word_sub{}], Pat.lam{Bk.Quan.Q0{}, 1n, Pat.lam{Bk.Quan.Q2{}, 3n, Pat.lam1(1n, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.con2{Name.tuple(), Pat.wcon(Pat.con0(Pg.Program.name.true()), Pat.var(2n)), Pat.on{Pat.on{Pat.on{Pat.def{1n}, 3n}, 1n}, 0n}}, Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.con2{Name.tuple(), Pat.wcon(Pat.con0(Pg.Program.name.false()), Pat.var(2n)), Pat.var(1n)}, Pat.is{Bk.Term.Efq{}}}}})}}}
    case Flt.sd_divmod_shl{}:
      Row{[Prim.flt{Flt.sd_divmod_fin{}}, Prim.bool_or{}, Prim.cmp_is_ge{}, Prim.word_cmp{}], Pat.lam{Bk.Quan.Q0{}, 1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.mat{Name.tuple(), Pat.prj{Pat.lam1(1n, Pat.prj{Pat.lam{Bk.Quan.Q2{}, 1n, Pat.mat{Pg.Program.name.unit(), Pat.let{Bk.Quan.Q0{}, Pat.ann{Pat.var(0n), Pat.on{Pat.ref(Name.word()), 4n}}, Pat.app1(Pat.on{Pat.on{Pat.on{Pat.app2(Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.var(6n)}, Pat.var(5n)), 4n}, 1n}, 3n}, Pat.app1(Pat.on{Pat.def{2n}, 2n}, Pat.app1(Pat.def{3n}, Pat.on{Pat.on{Pat.on{Pat.def{4n}, 5n}, 1n}, 3n})))}, Pat.is{Bk.Term.Efq{}}}}})}, Pat.is{Bk.Term.Efq{}}}}})}}}
    case Flt.sd_divmod_rec{}:
      Row{[Prim.flt{Flt.sd_divmod_shl{}}, Prim.word_shl_out{}], Pat.lam{Bk.Quan.Q0{}, 1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.app1(Pat.app2(Pat.on{Pat.app2(Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.var(5n)}, Pat.var(4n)), 1n}, Pat.var(2n)), Pat.on{Pat.on{Pat.on{Pat.def{2n}, 4n}, 3n}, 0n}), Pat.is{Bk.Term.Efq{}}}}})}}}
    case Flt.sd_divmod{}:
      Row{[Prim.word_zero{}, Prim.flt{Flt.sd_divmod_rec{}}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wnil(), 0n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.con2{Name.tuple(), Pat.wnil(), Pat.on{Pat.def{1n}, 1n}}}, Pat.is{Bk.Term.Efq{}}}}, Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.app1(Pat.app2(Pat.on{Pat.app2(Pat.app{Bk.Quan.Q0{}, Pat.def{2n}, Pat.var(3n)}, Pat.var(4n)), 2n}, Pat.var(0n)), Pat.app2(Pat.on{Pat.on{Pat.app2(Pat.def{0n}, Pat.var(4n)), 3n}, 1n}, Pat.var(0n)))}, Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}}}}}
    case Flt.real_div{}:
      Row{[Prim.flt{Flt.real_div_of{}}, Prim.nat_add{}, Prim.flt{Flt.sd_divmod{}}, Prim.flt{Flt.sd_cat{}}, Prim.word_zero{}, Prim.u32_add{}, Prim.u32_sub{}, Prim.u32_from_nat{}, Prim.flt{Flt.offset{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.app1(Pat.app1(Pat.on{Pat.app2(Pat.app1(Pat.def{1n}, Pat.on{Pat.app1(Pat.def{2n}, Pat.app1(Pat.on{Pat.def{2n}, 7n}, Pat.app1(Pat.on{Pat.def{2n}, 8n}, Pat.num(2n)))), 7n}), Pat.var(7n)), 6n}, Pat.app2(Pat.app1(Pat.app1(Pat.app2(Pat.def{3n}, Pat.var(7n)), Pat.on{Pat.app1(Pat.def{2n}, Pat.app1(Pat.on{Pat.def{2n}, 7n}, Pat.app1(Pat.on{Pat.def{2n}, 8n}, Pat.num(2n)))), 7n}), Pat.on{Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.app1(Pat.def{4n}, Pat.app1(Pat.on{Pat.def{2n}, 7n}, Pat.app1(Pat.on{Pat.def{2n}, 8n}, Pat.num(2n)))), Pat.var(7n)}, Pat.app1(Pat.def{5n}, Pat.app1(Pat.on{Pat.def{2n}, 7n}, Pat.app1(Pat.on{Pat.def{2n}, 8n}, Pat.num(2n))))), 4n}), Pat.var(1n))), Pat.app1(Pat.app1(Pat.def{6n}, Pat.app1(Pat.app1(Pat.def{7n}, Pat.on{Pat.on{Pat.def{7n}, 3n}, 0n}), Pat.app1(Pat.def{8n}, Pat.app1(Pat.on{Pat.def{2n}, 7n}, Pat.app1(Pat.on{Pat.def{2n}, 8n}, Pat.num(2n)))))), Pat.def{9n})), Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}})}}
    case Flt.div_of{}:
      Row{[Prim.bool_and{}, Prim.flt{Flt.real_div{}}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q2{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.on{Pat.on{Pat.def{1n}, 1n}, 0n}}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(1n)}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(1n)}, Pat.lam1(2n, Pat.con1{Name.fl_class_nan(), Pat.var(2n)})}}}}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.con0(Pg.Program.name.true())}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_inf(), Pat.var(2n)}, Pat.lam1(2n, Pat.con1{Name.fl_class_inf(), Pat.var(3n)})}}}}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.con0(Pg.Program.name.true())}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_zero(), Pat.var(2n)}, Pat.lam1(2n, Pat.con1{Name.fl_class_zero(), Pat.var(3n)})}}}}, Pat.case{Name.fl_class_num(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.case{Name.fl_class_inf(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_zero(), Pat.var(2n)}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_inf(), Pat.var(2n)}, Pat.case{Name.fl_class_num(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_num(), Pat.on{Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.var(4n)), Pat.var(3n)), 2n}, 1n}, 0n}}, Pat.is{Bk.Term.Efq{}}}}}}}, Pat.is{Bk.Term.Efq{}}}}}}}}}
    case Flt.div_class{}:
      Row{[Prim.flt{Flt.div_of{}}, Prim.bool_xor{}, Prim.flt{Flt.class_sign{}}], Pat.lam{Bk.Quan.Q2{}, 4n, Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(3n)), Pat.var(2n)), Pat.app1(Pat.app1(Pat.def{2n}, Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{3n}, Pat.var(2n)}, 1n}), Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{3n}, Pat.var(2n)}, 0n})), 1n}, 0n}}}
    case Flt.div{}:
      Row{[Prim.flt{Flt.class_round{}}, Prim.nat_add{}, Prim.flt{Flt.div_class{}}, Prim.flt{Flt.classify{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(2n, Pat.app1(Pat.app2(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(3n)), Pat.var(2n)), Pat.app1(Pat.app1(Pat.def{2n}, Pat.app1(Pat.app1(Pat.def{2n}, Pat.app1(Pat.on{Pat.def{2n}, 3n}, Pat.num(1n))), Pat.app1(Pat.on{Pat.def{2n}, 3n}, Pat.num(2n)))), Pat.app1(Pat.on{Pat.def{2n}, 3n}, Pat.num(1n)))), Pat.app2(Pat.app2(Pat.app2(Pat.app2(Pat.def{3n}, Pat.var(3n)), Pat.app1(Pat.on{Pat.def{2n}, 3n}, Pat.num(1n))), Pat.on{Pat.app2(Pat.app2(Pat.def{4n}, Pat.var(3n)), Pat.var(2n)), 1n}), Pat.on{Pat.app2(Pat.app2(Pat.def{4n}, Pat.var(3n)), Pat.var(2n)), 0n})))}}
    case Flt.f32_div{}:
      Row{[Prim.flt{Flt.f32_out{}}, Prim.flt{Flt.div{}}], Pat.lam1(2n, Pat.app1(Pat.def{1n}, Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.num(23n)), Pat.num(8n)), 1n}, 0n}))}
    case Flt.real_sqrt_of{}:
      Row{[Prim.flt{Flt.jam{}}, Prim.bool_not{}, Prim.flt{Flt.sd_is_zero{}}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.lam1(1n, Pat.con3(Name.fl_real(), Pat.con0(Pg.Program.name.false()), Pat.app1(Pat.on{Pat.on{Pat.def{1n}, 3n}, 2n}, Pat.app1(Pat.def{2n}, Pat.on{Pat.app2(Pat.def{3n}, Pat.var(3n)), 1n})), Pat.var(0n))), Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.isqrt_step{}:
      Row{[Prim.word_shl_put{}, Prim.word_shl{}, Prim.cmp_is_ge{}, Prim.word_cmp{}, Prim.bool_pick{}, Prim.word_sub{}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(2n, Pat.prj{Pat.mat{Name.tuple(), Pat.prj{Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.lam1(1n, Pat.mat{Pg.Program.name.unit(), Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.on{Pat.on{Pat.def{1n}, 4n}, 3n}, Pat.on{Pat.on{Pat.on{Pat.def{1n}, 4n}, 2n}, 0n}), Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.app1(Pat.on{Pat.def{1n}, 5n}, Pat.con0(Pg.Program.name.true())), Pat.on{Pat.on{Pat.def{2n}, 5n}, 2n}), Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.def{3n}, Pat.on{Pat.on{Pat.on{Pat.def{4n}, 6n}, 1n}, 0n}), Pat.con2{Name.tuple(), Pat.on{Pat.on{Pat.on{Pat.def{1n}, 7n}, 0n}, 4n}, Pat.on{Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{5n}, Pat.on{Pat.ref(Name.word()), 7n}}, 0n}, Pat.on{Pat.on{Pat.on{Pat.def{6n}, 7n}, 2n}, 1n}), 2n}}}}}, Pat.is{Bk.Term.Efq{}}})}}}, Pat.is{Bk.Term.Efq{}}}})}}
    case Flt.isqrt{}:
      Row{[Prim.word_zero{}, Prim.flt{Flt.isqrt_step{}}], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Pg.Program.name.wnil(), 0n, Bk.Quan.Q1{}, Pat.con2{Name.tuple(), Pat.on{Pat.def{1n}, 0n}, Pat.on{Pat.def{1n}, 0n}}, Pat.is{Bk.Term.Efq{}}}}}, Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.mat{Pg.Program.name.wcon(), Pat.prj{Pat.lam1(1n, Pat.prj{Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.mat{Pg.Program.name.unit(), Pat.app1(Pat.on{Pat.on{Pat.app2(Pat.def{2n}, Pat.var(3n)), 2n}, 1n}, Pat.on{Pat.app2(Pat.on{Pat.def{0n}, 4n}, Pat.var(3n)), 0n}), Pat.is{Bk.Term.Efq{}}}, Pat.is{Bk.Term.Efq{}}}}})}, Pat.is{Bk.Term.Efq{}}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.real_sqrt{}:
      Row{[Prim.nat_add{}, Prim.u32_sub{}, Prim.u32_from_nat{}, Prim.u32_is_ne{}, Prim.u32_and{}, Prim.u32_lit1{}, Prim.u32_lit0{}, Prim.flt{Flt.sd_resize{}}, Prim.nat_double{}, Prim.flt{Flt.sd_cat{}}, Prim.word_zero{}, Prim.flt{Flt.real_sqrt_of{}}, Prim.flt{Flt.isqrt{}}, Prim.bool_pick{}, Prim.word_shl{}, Prim.u32_shr{}, Prim.u32_add{}, Prim.bool_to_u32{}, Prim.flt{Flt.offset{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(2n, Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.on{Pat.def{1n}, 2n}, Pat.app1(Pat.on{Pat.def{1n}, 3n}, Pat.num(3n))), Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.on{Pat.def{2n}, 1n}, Pat.on{Pat.def{3n}, 0n}), Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.app1(Pat.def{4n}, Pat.app1(Pat.on{Pat.def{5n}, 0n}, Pat.def{6n})), Pat.def{7n}), Pat.let{Bk.Quan.Q2{}, Pat.app1(Pat.app1(Pat.app1(Pat.def{8n}, Pat.on{Pat.on{Pat.def{1n}, 2n}, 5n}), Pat.on{Pat.def{9n}, 2n}), Pat.on{Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.on{Pat.def{10n}, 2n}, Pat.var(5n)}, Pat.on{Pat.def{11n}, 2n}), 4n}), Pat.app1(Pat.app1(Pat.app2(Pat.def{12n}, Pat.app1(Pat.on{Pat.def{1n}, 3n}, Pat.num(2n))), Pat.app1(Pat.app2(Pat.on{Pat.def{13n}, 3n}, Pat.app1(Pat.on{Pat.def{1n}, 3n}, Pat.num(2n))), Pat.on{Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{14n}, Pat.app1(Pat.ref(Name.word()), Pat.on{Pat.ref(Name.base_nat_double()), 3n})}, 1n}, Pat.on{Pat.app1(Pat.def{15n}, Pat.on{Pat.def{9n}, 3n}), 0n}), 0n})), Pat.app1(Pat.def{16n}, Pat.app1(Pat.app1(Pat.def{17n}, Pat.app1(Pat.on{Pat.def{2n}, 2n}, Pat.on{Pat.def{18n}, 1n})), Pat.def{19n})))}}}})}}
    case Flt.sqrt_num{}:
      Row{[Prim.flt{Flt.real_sqrt{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.con1{Name.fl_class_nan(), Pat.con0(Pg.Program.name.true())}), Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.lam1(2n, Pat.con1{Name.fl_class_num(), Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(3n)), Pat.var(2n)), 1n}, 0n}}), Pat.is{Bk.Term.Efq{}}}}}}}
    case Flt.sqrt_class{}:
      Row{[Prim.flt{Flt.sqrt_num{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.prj{Pat.case{Name.fl_class_nan(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_nan(), Pat.var(0n)}, Pat.mat{Name.fl_class_inf(), Pat.prj{Pat.prj{Pat.case{Pg.Program.name.true(), 0n, Bk.Quan.Q1{}, Pat.mat{Pg.Program.name.unit(), Pat.con1{Name.fl_class_nan(), Pat.con0(Pg.Program.name.true())}, Pat.is{Bk.Term.Efq{}}}, Pat.case{Pg.Program.name.false(), 0n, Bk.Quan.Q1{}, Pat.mat{Pg.Program.name.unit(), Pat.con1{Name.fl_class_inf(), Pat.con0(Pg.Program.name.false())}, Pat.is{Bk.Term.Efq{}}}, Pat.is{Bk.Term.Efq{}}}}}}, Pat.case{Name.fl_class_zero(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_zero(), Pat.var(0n)}, Pat.mat{Name.fl_class_num(), Pat.prj{Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q1{}, Pat.mat{Pg.Program.name.unit(), Pat.on{Pat.on{Pat.on{Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(4n)), Pat.var(3n)), 2n}, 1n}, 0n}, Pat.is{Bk.Term.Efq{}}}, Pat.is{Bk.Term.Efq{}}}}}, Pat.is{Bk.Term.Efq{}}}}}}}}}
    case Flt.sqrt{}:
      Row{[Prim.flt{Flt.class_round{}}, Prim.nat_add{}, Prim.flt{Flt.sqrt_class{}}, Prim.flt{Flt.classify{}}], Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.app1(Pat.app2(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(2n)), Pat.var(1n)), Pat.app1(Pat.app1(Pat.def{2n}, Pat.app1(Pat.app1(Pat.def{2n}, Pat.app1(Pat.on{Pat.def{2n}, 2n}, Pat.num(1n))), Pat.app1(Pat.on{Pat.def{2n}, 2n}, Pat.num(3n)))), Pat.num(2n))), Pat.app1(Pat.app2(Pat.app2(Pat.def{3n}, Pat.var(2n)), Pat.app1(Pat.on{Pat.def{2n}, 2n}, Pat.num(1n))), Pat.on{Pat.app2(Pat.app2(Pat.def{4n}, Pat.var(2n)), Pat.var(1n)), 0n})))}}
    case Flt.f32_sqrt{}:
      Row{[Prim.flt{Flt.f32_out{}}, Prim.flt{Flt.sqrt{}}], Pat.lam1(1n, Pat.app1(Pat.def{1n}, Pat.on{Pat.app2(Pat.app2(Pat.def{2n}, Pat.num(23n)), Pat.num(8n)), 0n}))}
    case Flt.lsb{}:
      Row{[], Pat.prj{Pat.case{Name.zero(), 0n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wnil(), 0n, Bk.Quan.Q1{}, Pat.con0(Pg.Program.name.false()), Pat.is{Bk.Term.Efq{}}}}, Pat.case{Name.succ(), 1n, Bk.Quan.Q1{}, Pat.prj{Pat.case{Pg.Program.name.wcon(), 2n, Bk.Quan.Q1{}, Pat.var(1n), Pat.is{Bk.Term.Efq{}}}}, Pat.is{Bk.Term.Efq{}}}}}}
    case Flt.real_integral_of{}:
      Row{[Prim.bool_pick{}, Prim.flt{Flt.dir_is_up{}}, Prim.flt{Flt.lsb{}}, Prim.word_inc{}, Prim.flt{Flt.offset{}}], Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.prj{Pat.mat{Pg.Program.name.wcon(), Pat.prj{Pat.lam1(1n, Pat.prj{Pat.prj{Pat.mat{Pg.Program.name.wcon(), Pat.prj{Pat.lam1(1n, Pat.prj{Pat.lam{Bk.Quan.Q2{}, 1n, Pat.mat{Pg.Program.name.unit(), Pat.mat{Pg.Program.name.unit(), Pat.con3(Name.fl_real(), Pat.var(3n), Pat.on{Pat.app1(Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.on{Pat.ref(Name.word()), 4n}}, Pat.app1(Pat.app2(Pat.app2(Pat.on{Pat.on{Pat.def{2n}, 5n}, 3n}, Pat.var(2n)), Pat.var(1n)), Pat.on{Pat.on{Pat.def{3n}, 4n}, 0n})), Pat.on{Pat.on{Pat.def{4n}, 4n}, 0n}), 0n}, Pat.def{5n}), Pat.is{Bk.Term.Efq{}}}, Pat.is{Bk.Term.Efq{}}}}})}, Pat.is{Bk.Term.Efq{}}}}})}, Pat.is{Bk.Term.Efq{}}}}})}
    case Flt.real_integral{}:
      Row{[Prim.bool_pick{}, Prim.u32_is_ge{}, Prim.flt{Flt.offset{}}, Prim.flt{Flt.real_integral_of{}}, Prim.flt{Flt.shr_jam{}}, Prim.u32_to_nat{}, Prim.u32_min{}, Prim.u32_sub{}, Prim.u32_from_nat{}], Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Name.fl_real(), 3n, Bk.Quan.Q2{}, Pat.app1(Pat.app1(Pat.app1(Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.app{Bk.Quan.Q0{}, Pat.ref(Name.fl_real()), Pat.var(3n)}}, Pat.app1(Pat.on{Pat.def{2n}, 0n}, Pat.def{3n})), Pat.con3(Name.fl_real(), Pat.var(2n), Pat.var(1n), Pat.var(0n))), Pat.app1(Pat.app2(Pat.app2(Pat.on{Pat.def{4n}, 4n}, Pat.var(3n)), Pat.var(2n)), Pat.app1(Pat.app2(Pat.app1(Pat.def{5n}, Pat.app1(Pat.def{6n}, Pat.app1(Pat.app1(Pat.def{7n}, Pat.on{Pat.app1(Pat.def{8n}, Pat.def{3n}), 0n}), Pat.app1(Pat.def{9n}, Pat.succ(Pat.succ(Pat.var(3n))))))), Pat.succ(Pat.succ(Pat.var(3n)))), Pat.wcon(Pat.con0(Pg.Program.name.false()), Pat.wcon(Pat.con0(Pg.Program.name.false()), Pat.var(1n)))))), Pat.is{Bk.Term.Efq{}}}}})}
    case Flt.integral_class{}:
      Row{[Prim.flt{Flt.real_integral{}}], Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.prj{Pat.case{Name.fl_class_num(), 1n, Bk.Quan.Q1{}, Pat.con1{Name.fl_class_num(), Pat.on{Pat.app2(Pat.on{Pat.def{1n}, 2n}, Pat.var(1n)), 0n}}, Pat.lam1(2n, Pat.tup{Pat.var(1n), Pat.var(0n)})}}})}
    case Flt.integral{}:
      Row{[Prim.flt{Flt.class_round{}}, Prim.nat_add{}, Prim.flt{Flt.integral_class{}}, Prim.flt{Flt.classify{}}], Pat.lam1(1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.app1(Pat.app2(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(2n)), Pat.var(1n)), Pat.app1(Pat.on{Pat.def{2n}, 2n}, Pat.num(1n))), Pat.app1(Pat.app2(Pat.on{Pat.def{3n}, 3n}, Pat.app1(Pat.on{Pat.def{2n}, 2n}, Pat.num(1n))), Pat.on{Pat.app2(Pat.app2(Pat.def{4n}, Pat.var(2n)), Pat.var(1n)), 0n})))})}
    case Flt.f32_floor{}:
      Row{[Prim.flt{Flt.f32_out{}}, Prim.flt{Flt.integral{}}], Pat.lam1(1n, Pat.app1(Pat.def{1n}, Pat.on{Pat.app2(Pat.app2(Pat.app1(Pat.def{2n}, Pat.con0(Name.fl_dir_floor())), Pat.num(23n)), Pat.num(8n)), 0n}))}
    case Flt.f32_ceil{}:
      Row{[Prim.flt{Flt.f32_out{}}, Prim.flt{Flt.integral{}}], Pat.lam1(1n, Pat.app1(Pat.def{1n}, Pat.on{Pat.app2(Pat.app2(Pat.app1(Pat.def{2n}, Pat.con0(Name.fl_dir_ceil())), Pat.num(23n)), Pat.num(8n)), 0n}))}
    case Flt.f32_trunc{}:
      Row{[Prim.flt{Flt.f32_out{}}, Prim.flt{Flt.integral{}}], Pat.lam1(1n, Pat.app1(Pat.def{1n}, Pat.on{Pat.app2(Pat.app2(Pat.app1(Pat.def{2n}, Pat.con0(Name.fl_dir_trunc())), Pat.num(23n)), Pat.num(8n)), 0n}))}
    case Flt.convert_u{}:
      Row{[Prim.flt{Flt.round{}}, Prim.flt{Flt.offset{}}], Pat.lam{Bk.Quan.Q2{}, 3n, Pat.lam1(1n, Pat.app1(Pat.app2(Pat.app2(Pat.app2(Pat.def{1n}, Pat.var(3n)), Pat.var(2n)), Pat.var(1n)), Pat.con3(Name.fl_real(), Pat.con0(Pg.Program.name.false()), Pat.var(0n), Pat.def{2n})))}}
    case Flt.f32_convert{}:
      Row{[Prim.flt{Flt.convert_u{}}], Pat.lam1(1n, Pat.on{Pat.app2(Pat.app2(Pat.app2(Pat.def{1n}, Pat.num(23n)), Pat.num(8n)), Pat.num(32n)), 0n})}

def Prim.row(p: Prim) -> Row:
  match p:
    case Prim.nat_add{}:
      Row{[], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(1n, Pat.var(0n)), Pat.lam1(1n, Pat.succ(Pat.call2(0n, 1n, 0n)))}}
    case Prim.nat_sub{}:
      Row{[], Pat.nat{Bk.Quan.Q2{}, Pat.lam1(1n, Pat.con0(Name.zero())), Pat.nat{Bk.Quan.Q1{}, Pat.succ(Pat.var(0n)), Pat.call2(0n, 1n, 0n)}}}
    case Prim.nat_mul{}:
      Row{[Prim.nat_add{}], Pat.nat{Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.con0(Name.zero())},
        Pat.lam{Bk.Quan.Q2{}, 1n, Pat.app1(Pat.call1(1n, 0n), Pat.app2(Pat.call1(0n, 1n), Pat.var(0n)))}}}
    case Prim.nat_double{}:
      Row{[], Pat.nat{Bk.Quan.Q1{}, Pat.con0(Name.zero()), Pat.succ(Pat.succ(Pat.call1(0n, 0n)))}}
    case Prim.nat_cmp{}:
      Row{[], Pat.nat{Bk.Quan.Q1{}, Pat.nat{Bk.Quan.Q1{}, Pat.con0(Name.eq()), Pat.con0(Name.lt())},
        Pat.nat{Bk.Quan.Q1{}, Pat.con0(Name.gt()), Pat.call2(0n, 1n, 0n)}}}
    case Prim.nat_is_eq{}:
      Row{[Prim.cmp_is_eq{}, Prim.nat_cmp{}], Pat.after()}
    case Prim.nat_is_ne{}:
      Row{[Prim.bool_not{}, Prim.cmp_is_eq{}, Prim.nat_cmp{}], Pat.after2()}
    case Prim.nat_is_lt{}:
      Row{[Prim.cmp_is_lt{}, Prim.nat_cmp{}], Pat.after()}
    case Prim.nat_is_le{}:
      Row{[Prim.cmp_is_le{}, Prim.nat_cmp{}], Pat.after()}
    case Prim.nat_is_gt{}:
      Row{[Prim.cmp_is_gt{}, Prim.nat_cmp{}], Pat.after()}
    case Prim.nat_is_ge{}:
      Row{[Prim.cmp_is_ge{}, Prim.nat_cmp{}], Pat.after()}
    case Prim.nat_min{}:
      Row{[], Pat.nat{Bk.Quan.Q2{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.con0(Name.zero())},
        Pat.nat{Bk.Quan.Q2{}, Pat.con0(Name.zero()), Pat.succ(Pat.app2(Pat.app2(Pat.def{0n}, Pat.var(1n)), Pat.var(0n)))}}}
    case Prim.nat_max{}:
      Row{[], Pat.nat{Bk.Quan.Q2{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.var(0n)},
        Pat.nat{Bk.Quan.Q2{}, Pat.succ(Pat.var(0n)), Pat.succ(Pat.app2(Pat.app2(Pat.def{0n}, Pat.var(1n)), Pat.var(0n)))}}}
    case Prim.word_cmp{}:
      Row{[Prim.word_cmp_fin{}], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(2n, Pat.con0(Name.eq())), Pat.bits(Pat.bits(Pat.app1(Pat.call2(1n, 3n, 1n), Pat.call3(0n, 4n, 2n, 0n))))}}
    case Prim.word_to_nat{}:
      Row{[Prim.nat_double{}], Pat.nat{Bk.Quan.Q2{}, Pat.lam1(1n, Pat.con0(Name.zero())),
        Pat.first(Pat.app1(Pat.def{1n}, Pat.call2(0n, 1n, 0n)), Pat.succ(Pat.app1(Pat.def{1n}, Pat.call2(0n, 1n, 0n))))}}
    case Prim.u32_add{}:
      Row{[Prim.word_add{}], Pat.u32_two(Bk.Quan.Q1{})}
    case Prim.u32_sub{}:
      Row{[Prim.word_sub{}], Pat.u32_two(Bk.Quan.Q1{})}
    case Prim.u32_mul{}:
      Row{[Prim.word_mul{}], Pat.u32_two(Bk.Quan.Q2{})}
    case Prim.u32_and{}:
      Row{[Prim.word_and{}], Pat.u32_two(Bk.Quan.Q1{})}
    case Prim.u32_or{}:
      Row{[Prim.word_or{}], Pat.u32_two(Bk.Quan.Q1{})}
    case Prim.u32_xor{}:
      Row{[Prim.word_xor{}], Pat.u32_two(Bk.Quan.Q1{})}
    case Prim.u32_not{}:
      Row{[Prim.word_not{}], Pat.u32_one()}
    case Prim.u32_inc{}:
      Row{[Prim.word_inc{}], Pat.u32_one()}
    case Prim.u32_shl{}:
      Row{[Prim.word_shl{}], Pat.u32_one()}
    case Prim.u32_shr{}:
      Row{[Prim.word_shr{}], Pat.u32_one()}
    case Prim.u32_shln{}:
      Row{[Prim.u32_shl{}], Pat.times()}
    case Prim.u32_shrn{}:
      Row{[Prim.u32_shr{}], Pat.times()}
    case Prim.u32_cmp{}:
      Row{[Prim.word_cmp{}], Pat.one{Name.u32(), 1n, Bk.Quan.Q1{}, Pat.one{Name.u32(), 1n, Bk.Quan.Q1{}, Pat.on{Pat.on{Pat.app1(Pat.def{1n}, Pat.num(32n)), 1n}, 0n}}}}
    case Prim.u32_is_eq{}:
      Row{[Prim.cmp_is_eq{}, Prim.u32_cmp{}], Pat.after()}
    case Prim.u32_is_ne{}:
      Row{[Prim.bool_not{}, Prim.cmp_is_eq{}, Prim.u32_cmp{}], Pat.after2()}
    case Prim.u32_is_lt{}:
      Row{[Prim.cmp_is_lt{}, Prim.u32_cmp{}], Pat.after()}
    case Prim.u32_is_le{}:
      Row{[Prim.cmp_is_le{}, Prim.u32_cmp{}], Pat.after()}
    case Prim.u32_is_gt{}:
      Row{[Prim.cmp_is_gt{}, Prim.u32_cmp{}], Pat.after()}
    case Prim.u32_is_ge{}:
      Row{[Prim.cmp_is_ge{}, Prim.u32_cmp{}], Pat.after()}
    case Prim.u32_is_zero{}:
      Row{[Prim.u32_is_eq{}, Prim.u32_lit0{}], Pat.lam1(1n, Pat.app1(Pat.call1(1n, 0n), Pat.def{2n}))}
    case Prim.u32_min{}:
      Row{[Prim.bool_pick{}, Prim.u32_is_lt{}], Pat.pick(Pat.var(1n), Pat.var(0n))}
    case Prim.u32_max{}:
      Row{[Prim.bool_pick{}, Prim.u32_is_lt{}], Pat.pick(Pat.var(0n), Pat.var(1n))}
    case Prim.u32_to_nat{}:
      Row{[Prim.word_to_nat{}], Pat.one{Name.u32(), 1n, Bk.Quan.Q1{}, Pat.on{Pat.app1(Pat.def{1n}, Pat.num(32n)), 0n}}}
    case Prim.u32_from_nat{}:
      Row{[Prim.u32_lit0{}, Prim.u32_inc{}], Pat.nat{Bk.Quan.Q1{}, Pat.def{1n}, Pat.app1(Pat.def{2n}, Pat.call1(0n, 0n))}}
    case Prim.byte_is_eq{}:
      Row{[Prim.cmp_is_eq{}, Prim.word_cmp{}], Pat.lam1(2n, Pat.app1(Pat.def{1n}, Pat.on{Pat.on{Pat.app1(Pat.def{2n}, Pat.num(8n)), 1n}, 0n}))}
    case Prim.byte_from_u32{}:
      Row{[Prim.word_low{}], Pat.one{Name.u32(), 1n, Bk.Quan.Q1{}, Pat.byte()}}
    case Prim.byte_to_u32{}:
      Row{[Prim.word_pad{}], Pat.lam1(1n, Pat.con1{Name.u32(), Pat.byte()})}
    case Prim.bool_not{}:
      Row{[], Pat.bool{Pat.bit(True{}), Pat.bit(False{})}}
    case Prim.bool_and{}:
      Row{[], Pat.bool{Pat.lam1(1n, Pat.bit(False{})), Pat.lam1(1n, Pat.var(0n))}}
    case Prim.bool_or{}:
      Row{[], Pat.bool{Pat.lam1(1n, Pat.var(0n)), Pat.lam1(1n, Pat.bit(True{}))}}
    case Prim.bool_xor{}:
      Row{[Prim.bool_not{}], Pat.bool{Pat.lam1(1n, Pat.var(0n)), Pat.lam1(1n, Pat.call1(1n, 0n))}}
    case Prim.bool_cmp{}:
      Row{[], Pat.bool{Pat.bool{Pat.con0(Name.eq()), Pat.con0(Name.lt())}, Pat.bool{Pat.con0(Name.gt()), Pat.con0(Name.eq())}}}
    case Prim.bool_full_add{}:
      Row{[Prim.bool_xor{}, Prim.bool_and{}, Prim.bool_not{}, Prim.bool_or{}], Pat.bool{
        Pat.lam{Bk.Quan.Q2{}, 2n, Pat.con2{Name.tuple(), Pat.call2(1n, 1n, 0n), Pat.call2(2n, 1n, 0n)}},
        Pat.lam{Bk.Quan.Q2{}, 2n, Pat.con2{Name.tuple(), Pat.app1(Pat.def{3n}, Pat.call2(1n, 1n, 0n)), Pat.call2(4n, 1n, 0n)}}}}
    case Prim.bool_pick{}:
      Row{[], Pat.lam{Bk.Quan.Q0{}, 1n, Pat.bool{Pat.lam1(2n, Pat.var(0n)), Pat.lam1(2n, Pat.var(1n))}}}
    case Prim.cmp_is_eq{}:
      Row{[], Pat.if(Name.eq(), True{}, False{})}
    case Prim.cmp_is_lt{}:
      Row{[], Pat.if(Name.lt(), True{}, False{})}
    case Prim.cmp_is_le{}:
      Row{[], Pat.if(Name.gt(), False{}, True{})}
    case Prim.cmp_is_gt{}:
      Row{[], Pat.if(Name.gt(), True{}, False{})}
    case Prim.cmp_is_ge{}:
      Row{[], Pat.if(Name.lt(), False{}, True{})}
    case Prim.word_zero{}:
      Row{[], Pat.nat{Bk.Quan.Q1{}, Pat.wnil(), Pat.wcon(Pat.bit(False{}), Pat.call1(0n, 0n))}}
    case Prim.word_not{}:
      Row{[Prim.bool_not{}], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wnil()), Pat.bits(Pat.wcon(Pat.call1(1n, 1n), Pat.call2(0n, 2n, 0n)))}}
    case Prim.word_and{}:
      Row{[Prim.bool_and{}], Pat.both()}
    case Prim.word_or{}:
      Row{[Prim.bool_or{}], Pat.both()}
    case Prim.word_xor{}:
      Row{[Prim.bool_xor{}], Pat.both()}
    case Prim.word_shl_put{}:
      Row{[], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(2n, Pat.wnil()), Pat.lam1(1n, Pat.bits(Pat.wcon(Pat.var(2n), Pat.call3(0n, 3n, 1n, 0n))))}}
    case Prim.word_shl{}:
      Row{[Prim.word_shl_put{}], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wnil()), Pat.bits(Pat.wcon(Pat.bit(False{}), Pat.call3(1n, 2n, 1n, 0n)))}}
    case Prim.word_shr_pad{}:
      Row{[], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wcon(Pat.bit(False{}), Pat.var(0n))), Pat.bits(Pat.wcon(Pat.var(1n), Pat.call2(0n, 2n, 0n)))}}
    case Prim.word_shr{}:
      Row{[Prim.word_shr_pad{}], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wnil()), Pat.bits(Pat.call2(1n, 2n, 0n))}}
    case Prim.word_cmp_fin{}:
      Row{[Prim.bool_cmp{}], Pat.lam1(2n, Pat.prj{Pat.case{Name.lt(), 0n, Bk.Quan.Q1{}, Pat.con0(Name.lt()),
        Pat.case{Name.eq(), 0n, Bk.Quan.Q1{}, Pat.call2(1n, 1n, 0n), Pat.case{Name.gt(), 0n, Bk.Quan.Q1{}, Pat.con0(Name.gt()), Pat.is{Bk.Term.Efq{}}}}}})}
    case Prim.word_inc{}:
      Row{[], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(1n, Pat.wnil()),
        Pat.first(Pat.wcon(Pat.bit(True{}), Pat.var(0n)), Pat.wcon(Pat.bit(False{}), Pat.call2(0n, 1n, 0n)))}}
    case Prim.word_adc{}:
      Row{[Prim.bool_full_add{}, Prim.bool_not{}], Pat.adc()}
    case Prim.word_add{}:
      Row{[Prim.word_adc{}], Pat.sum(False{})}
    case Prim.word_sub{}:
      Row{[Prim.word_adc{}], Pat.sum(True{})}
    case Prim.word_mul_go{}:
      Row{[Prim.word_shl{}, Prim.word_add{}], Pat.mul_go()}
    case Prim.word_mul{}:
      Row{[Prim.word_mul_go{}, Prim.word_zero{}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(2n, Pat.app1(
        Pat.app2(Pat.on{Pat.on{Pat.app2(Pat.def{1n}, Pat.var(2n)), 2n}, 1n}, Pat.var(0n)), Pat.call1(2n, 2n)))}}
    case Prim.word_low{}:
      Row{[], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(2n, Pat.wnil()), Pat.copy()}}
    case Prim.word_pad{}:
      Row{[Prim.word_zero{}], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(2n, Pat.call1(1n, 1n)), Pat.copy()}}
    case Prim.u32_lit0{}:
      Row{[], Pat.con1{Name.u32(), Pat.is{Pg.Program.word(32n, Word.zero(32n))}}}
    case Prim.word_shl_out_con{}:
      Row{[], Pat.lam{Bk.Quan.Q0{}, 1n, Pat.lam1(1n, Pat.one{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.con2{Name.tuple(), Pat.var(1n), Pat.wcon(Pat.var(2n), Pat.var(0n))}})}}
    case Prim.word_shl_out{}:
      Row{[Prim.word_shl_out_con{}], Pat.nat{Bk.Quan.Q1{}, Pat.lam1(2n, Pat.con2{Name.tuple(), Pat.var(1n), Pat.wnil()}),
        Pat.lam1(1n, Pat.bits(Pat.app1(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.var(3n)}, 2n}, Pat.call3(0n, 3n, 1n, 0n))))}}
    case Prim.u32_divmod_go_fin{}:
      Row{[Prim.u32_sub{}], Pat.lam{Bk.Quan.Q0{}, 1n, Pat.lam{Bk.Quan.Q2{}, 2n, Pat.lam1(1n, Pat.when(
        Pat.con2{Name.tuple(), Pat.wcon(Pat.bit(True{}), Pat.var(2n)), Pat.call2(1n, 1n, 0n)},
        Pat.con2{Name.tuple(), Pat.wcon(Pat.bit(False{}), Pat.var(2n)), Pat.var(1n)}))}}}
    case Prim.u32_divmod_go_shl{}:
      Row{[Prim.u32_divmod_go_fin{}, Prim.bool_or{}, Prim.u32_is_ge{}], Pat.divmod_shl()}
    case Prim.u32_divmod_go_rec{}:
      Row{[Prim.u32_divmod_go_shl{}, Prim.word_shl_out{}], Pat.divmod_rec()}
    case Prim.u32_divmod_go{}:
      Row{[Prim.u32_lit0{}, Prim.u32_divmod_go_rec{}], Pat.nat{Bk.Quan.Q1{},
        Pat.one{Pg.Program.name.wnil(), 0n, Bk.Quan.Q1{}, Pat.lam{Bk.Quan.Q2{}, 1n, Pat.con2{Name.tuple(), Pat.wnil(), Pat.def{1n}}}},
        Pat.bits(Pat.lam{Bk.Quan.Q2{}, 1n, Pat.app1(Pat.app2(Pat.on{Pat.app{Bk.Quan.Q0{}, Pat.def{2n}, Pat.var(3n)}, 2n}, Pat.var(0n)),
          Pat.app2(Pat.call2(0n, 3n, 1n), Pat.var(0n)))})}}
    case Prim.u32_div_fin{}:
      Row{[], Pat.one{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.con1{Name.u32(), Pat.var(1n)}}}
    case Prim.u32_div_if{}:
      Row{[Prim.u32_lit0{}, Prim.u32_div_fin{}, Prim.u32_divmod_go{}], Pat.lam1(2n, Pat.when(Pat.def{1n}, Pat.app1(Pat.def{2n}, Pat.divmod(3n))))}
    case Prim.u32_div{}:
      Row{[Prim.u32_div_if{}, Prim.u32_is_zero{}], Pat.unless_zero()}
    case Prim.u32_mod_fin{}:
      Row{[], Pat.one{Name.tuple(), 2n, Bk.Quan.Q1{}, Pat.var(0n)}}
    case Prim.u32_mod_if{}:
      Row{[Prim.u32_mod_fin{}, Prim.u32_divmod_go{}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.lam1(1n, Pat.when(Pat.con1{Name.u32(), Pat.var(1n)}, Pat.app1(Pat.def{1n}, Pat.divmod(2n))))}}
    case Prim.u32_mod{}:
      Row{[Prim.u32_mod_if{}, Prim.u32_is_zero{}], Pat.unless_zero()}
    case Prim.nat_divmod_go{}:
      Row{[], Pat.nat{Bk.Quan.Q2{}, Pat.lam1(3n, Pat.con2{Name.tuple(), Pat.var(1n), Pat.var(0n)}), Pat.nat{Bk.Quan.Q1{},
        Pat.lam1(2n, Pat.app1(Pat.app1(Pat.call2(0n, 2n, 0n), Pat.succ(Pat.var(1n))), Pat.con0(Name.zero()))),
        Pat.lam1(2n, Pat.app1(Pat.call3(0n, 3n, 2n, 1n), Pat.succ(Pat.var(0n))))}}}
    case Prim.nat_divmod{}:
      Row{[Prim.nat_divmod_go{}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.nat{Bk.Quan.Q1{}, Pat.con2{Name.tuple(), Pat.con0(Name.zero()), Pat.var(0n)},
        Pat.app1(Pat.app1(Pat.call2(1n, 1n, 0n), Pat.con0(Name.zero())), Pat.con0(Name.zero()))}}}
    case Prim.u32_lit1{}:
      Row{[], Pat.lit(1)}
    case Prim.u32_lit_5{}:
      Row{[], Pat.lit(1431655765)}
    case Prim.u32_lit_3{}:
      Row{[], Pat.lit(858993459)}
    case Prim.u32_lit_f{}:
      Row{[], Pat.lit(252645135)}
    case Prim.u32_lit_01{}:
      Row{[], Pat.lit(16843009)}
    case Prim.bool_to_u32{}:
      Row{[Prim.u32_lit0{}, Prim.u32_lit1{}], Pat.bool{Pat.def{1n}, Pat.def{2n}}}
    case Prim.u32_log2_go{}:
      Row{[Prim.u32_to_nat{}, Prim.u32_shln{}, Prim.u32_lit1{}, Prim.nat_mul{}, Prim.bool_to_u32{}, Prim.u32_is_ne{}, Prim.u32_shrn{}, Prim.u32_lit0{}, Prim.nat_add{}], Pat.log2_go()}
    case Prim.u32_popcount{}:
      Row{[Prim.u32_sub{}, Prim.u32_and{}, Prim.u32_shrn{}, Prim.u32_lit_5{}, Prim.u32_add{}, Prim.u32_lit_3{}, Prim.u32_lit_f{}, Prim.u32_to_nat{}, Prim.u32_mul{}, Prim.u32_lit_01{}], Pat.popcount()}
    case Prim.u32_ctz{}:
      Row{[Prim.u32_popcount{}, Prim.u32_and{}, Prim.u32_not{}, Prim.u32_sub{}, Prim.u32_lit1{}], Pat.lam{Bk.Quan.Q2{}, 1n, Pat.app1(Pat.def{1n},
        Pat.app1(Pat.app1(Pat.def{2n}, Pat.call1(3n, 0n)), Pat.app1(Pat.call1(4n, 0n), Pat.def{5n})))}}
    case Prim.u32_log2{}:
      Row{[Prim.u32_log2_go{}], Pat.lam1(1n, Pat.app1(Pat.app2(Pat.app2(Pat.def{1n}, Pat.num(5n)), Pat.var(0n)), Pat.num(0n)))}
    case Prim.flt{f}:
      Flt.row(f)

# Names of Base
# -------------

def Names.bool() -> List<&2, Named>:
  [Named{[110, 111, 116], Prim.bool_not{}},
    Named{[97, 110, 100], Prim.bool_and{}},
    Named{[111, 114], Prim.bool_or{}},
    Named{[120, 111, 114], Prim.bool_xor{}},
    Named{[99, 109, 112], Prim.bool_cmp{}},
    Named{[102, 117, 108, 108, 95, 95, 97, 100, 100], Prim.bool_full_add{}},
    Named{[112, 105, 99, 107], Prim.bool_pick{}},
    Named{[116, 111, 95, 95, 117, 51, 50], Prim.bool_to_u32{}}]

def Names.cmp() -> List<&2, Named>:
  [Named{[105, 115, 95, 95, 101, 113], Prim.cmp_is_eq{}},
    Named{[105, 115, 95, 95, 108, 116], Prim.cmp_is_lt{}},
    Named{[105, 115, 95, 95, 108, 101], Prim.cmp_is_le{}},
    Named{[105, 115, 95, 95, 103, 116], Prim.cmp_is_gt{}},
    Named{[105, 115, 95, 95, 103, 101], Prim.cmp_is_ge{}}]

def Names.nat() -> List<&2, Named>:
  [Named{[97, 100, 100], Prim.nat_add{}},
    Named{[115, 117, 98], Prim.nat_sub{}},
    Named{[109, 117, 108], Prim.nat_mul{}},
    Named{[100, 111, 117, 98, 108, 101], Prim.nat_double{}},
    Named{[99, 109, 112], Prim.nat_cmp{}},
    Named{[105, 115, 95, 95, 101, 113], Prim.nat_is_eq{}},
    Named{[105, 115, 95, 95, 110, 101], Prim.nat_is_ne{}},
    Named{[105, 115, 95, 95, 108, 116], Prim.nat_is_lt{}},
    Named{[105, 115, 95, 95, 108, 101], Prim.nat_is_le{}},
    Named{[105, 115, 95, 95, 103, 116], Prim.nat_is_gt{}},
    Named{[105, 115, 95, 95, 103, 101], Prim.nat_is_ge{}},
    Named{[109, 105, 110], Prim.nat_min{}},
    Named{[109, 97, 120], Prim.nat_max{}},
    Named{[100, 105, 118, 109, 111, 100], Prim.nat_divmod{}},
    Named{[100, 105, 118, 109, 111, 100, 46, 103, 111], Prim.nat_divmod_go{}}]

def Names.word() -> List<&2, Named>:
  [Named{[99, 109, 112], Prim.word_cmp{}},
    Named{[116, 111, 95, 95, 110, 97, 116], Prim.word_to_nat{}},
    Named{[122, 101, 114, 111], Prim.word_zero{}},
    Named{[110, 111, 116], Prim.word_not{}},
    Named{[97, 110, 100], Prim.word_and{}},
    Named{[111, 114], Prim.word_or{}},
    Named{[120, 111, 114], Prim.word_xor{}},
    Named{[115, 104, 108, 46, 112, 117, 116], Prim.word_shl_put{}},
    Named{[115, 104, 108], Prim.word_shl{}},
    Named{[115, 104, 114, 46, 112, 97, 100], Prim.word_shr_pad{}},
    Named{[115, 104, 114], Prim.word_shr{}},
    Named{[99, 109, 112, 46, 102, 105, 110], Prim.word_cmp_fin{}},
    Named{[105, 110, 99], Prim.word_inc{}},
    Named{[97, 100, 99, 46, 103, 114, 111, 117, 112], Prim.word_adc{}},
    Named{[97, 100, 100], Prim.word_add{}},
    Named{[115, 117, 98], Prim.word_sub{}},
    Named{[109, 117, 108, 46, 103, 111], Prim.word_mul_go{}},
    Named{[109, 117, 108], Prim.word_mul{}},
    Named{[115, 104, 108, 46, 111, 117, 116], Prim.word_shl_out{}},
    Named{[115, 104, 108, 46, 111, 117, 116, 46, 99, 111, 110], Prim.word_shl_out_con{}}]

def Names.u32() -> List<&2, Named>:
  [Named{[97, 100, 100], Prim.u32_add{}},
    Named{[115, 117, 98], Prim.u32_sub{}},
    Named{[109, 117, 108], Prim.u32_mul{}},
    Named{[97, 110, 100], Prim.u32_and{}},
    Named{[111, 114], Prim.u32_or{}},
    Named{[120, 111, 114], Prim.u32_xor{}},
    Named{[110, 111, 116], Prim.u32_not{}},
    Named{[105, 110, 99], Prim.u32_inc{}},
    Named{[115, 104, 108], Prim.u32_shl{}},
    Named{[115, 104, 114], Prim.u32_shr{}},
    Named{[115, 104, 108, 110], Prim.u32_shln{}},
    Named{[115, 104, 114, 110], Prim.u32_shrn{}},
    Named{[99, 109, 112], Prim.u32_cmp{}},
    Named{[105, 115, 95, 95, 101, 113], Prim.u32_is_eq{}},
    Named{[105, 115, 95, 95, 110, 101], Prim.u32_is_ne{}},
    Named{[105, 115, 95, 95, 108, 116], Prim.u32_is_lt{}},
    Named{[105, 115, 95, 95, 108, 101], Prim.u32_is_le{}},
    Named{[105, 115, 95, 95, 103, 116], Prim.u32_is_gt{}},
    Named{[105, 115, 95, 95, 103, 101], Prim.u32_is_ge{}},
    Named{[105, 115, 95, 95, 122, 101, 114, 111], Prim.u32_is_zero{}},
    Named{[109, 105, 110], Prim.u32_min{}},
    Named{[109, 97, 120], Prim.u32_max{}},
    Named{[116, 111, 95, 95, 110, 97, 116], Prim.u32_to_nat{}},
    Named{[102, 114, 111, 109, 95, 95, 110, 97, 116], Prim.u32_from_nat{}},
    Named{[108, 105, 116, 48], Prim.u32_lit0{}},
    Named{[100, 105, 118], Prim.u32_div{}},
    Named{[109, 111, 100], Prim.u32_mod{}},
    Named{[100, 105, 118, 46, 105, 102], Prim.u32_div_if{}},
    Named{[100, 105, 118, 46, 102, 105, 110], Prim.u32_div_fin{}},
    Named{[109, 111, 100, 46, 105, 102], Prim.u32_mod_if{}},
    Named{[109, 111, 100, 46, 102, 105, 110], Prim.u32_mod_fin{}},
    Named{[100, 105, 118, 109, 111, 100, 46, 103, 111], Prim.u32_divmod_go{}},
    Named{[100, 105, 118, 109, 111, 100, 46, 103, 111, 46, 114, 101, 99], Prim.u32_divmod_go_rec{}},
    Named{[100, 105, 118, 109, 111, 100, 46, 103, 111, 46, 115, 104, 108], Prim.u32_divmod_go_shl{}},
    Named{[100, 105, 118, 109, 111, 100, 46, 103, 111, 46, 102, 105, 110], Prim.u32_divmod_go_fin{}},
    Named{[112, 111, 112, 99, 111, 117, 110, 116], Prim.u32_popcount{}},
    Named{[99, 116, 122], Prim.u32_ctz{}},
    Named{[108, 111, 103, 50], Prim.u32_log2{}},
    Named{[108, 111, 103, 50, 46, 103, 111], Prim.u32_log2_go{}},
    Named{[108, 105, 116, 49], Prim.u32_lit1{}},
    Named{[108, 105, 116, 49, 52, 51, 49, 54, 53, 53, 55, 54, 53], Prim.u32_lit_5{}},
    Named{[108, 105, 116, 56, 53, 56, 57, 57, 51, 52, 53, 57], Prim.u32_lit_3{}},
    Named{[108, 105, 116, 50, 53, 50, 54, 52, 53, 49, 51, 53], Prim.u32_lit_f{}},
    Named{[108, 105, 116, 49, 54, 56, 52, 51, 48, 48, 57], Prim.u32_lit_01{}},
    Named{[108, 105, 116, 50, 49, 52, 51, 50, 56, 57, 51, 52, 52], Prim.flt{Flt.lit_2143289344{}}},
    Named{[108, 105, 116, 50, 49, 52, 55, 52, 56, 51, 54, 52, 55], Prim.flt{Flt.lit_2147483647{}}},
    Named{[108, 105, 116, 50, 49, 51, 57, 48, 57, 53, 48, 52, 49], Prim.flt{Flt.lit_2139095041{}}},
    Named{[108, 105, 116, 50], Prim.flt{Flt.lit_2{}}},
    Named{[108, 105, 116, 54, 53, 53, 51, 54], Prim.flt{Flt.lit_65536{}}},
    Named{[108, 105, 116, 51], Prim.flt{Flt.lit_3{}}}]

def Names.float() -> List<&2, Named>:
  [Named{[112, 97, 99, 107, 46, 111, 102], Prim.flt{Flt.pack_of{}}},
    Named{[112, 97, 99, 107], Prim.flt{Flt.pack{}}},
    Named{[105, 110, 102], Prim.flt{Flt.inf{}}},
    Named{[122, 101, 114, 111], Prim.flt{Flt.zero{}}},
    Named{[114, 111, 117, 110, 100, 46, 105, 102], Prim.flt{Flt.round_if{}}},
    Named{[111, 102, 102, 115, 101, 116], Prim.flt{Flt.offset{}}},
    Named{[98, 105, 97, 115], Prim.flt{Flt.bias{}}},
    Named{[101, 109, 105, 110], Prim.flt{Flt.emin{}}},
    Named{[68, 105, 114, 46, 105, 115, 95, 95, 117, 112], Prim.flt{Flt.dir_is_up{}}},
    Named{[114, 111, 117, 110, 100, 46, 102, 105, 101, 108, 100], Prim.flt{Flt.round_field{}}},
    Named{[105, 110, 102, 95, 95, 102, 105, 101, 108, 100], Prim.flt{Flt.inf_field{}}},
    Named{[114, 111, 117, 110, 100, 46, 98, 105, 116, 115], Prim.flt{Flt.round_bits{}}},
    Named{[114, 111, 117, 110, 100, 46, 117, 112], Prim.flt{Flt.round_up{}}},
    Named{[106, 97, 109], Prim.flt{Flt.jam{}}},
    Named{[115, 104, 114, 95, 95, 106, 97, 109, 46, 115, 116, 101, 112], Prim.flt{Flt.shr_jam_step{}}},
    Named{[115, 104, 114, 95, 95, 106, 97, 109], Prim.flt{Flt.shr_jam{}}},
    Named{[114, 111, 117, 110, 100, 46, 102, 105, 110, 97, 108], Prim.flt{Flt.round_final{}}},
    Named{[114, 111, 117, 110, 100, 46, 119, 105, 100, 101], Prim.flt{Flt.round_wide{}}},
    Named{[110, 111, 114, 109, 97, 108, 105, 122, 101, 46, 105, 102], Prim.flt{Flt.normalize_if{}}},
    Named{[110, 111, 114, 109, 97, 108, 105, 122, 101], Prim.flt{Flt.normalize{}}},
    Named{[114, 111, 117, 110, 100], Prim.flt{Flt.round{}}},
    Named{[67, 108, 97, 115, 115, 46, 114, 111, 117, 110, 100], Prim.flt{Flt.class_round{}}},
    Named{[82, 101, 97, 108, 46, 114, 101, 115, 105, 122, 101], Prim.flt{Flt.real_resize{}}},
    Named{[115, 117, 109, 46, 100, 105, 102, 102], Prim.flt{Flt.sum_diff{}}},
    Named{[115, 117, 109, 46, 115, 105, 103, 110, 101, 100], Prim.flt{Flt.sum_signed{}}},
    Named{[115, 117, 109, 46, 97, 108, 105, 103, 110], Prim.flt{Flt.sum_align{}}},
    Named{[115, 117, 109, 46, 111, 102], Prim.flt{Flt.sum_of{}}},
    Named{[115, 117, 109], Prim.flt{Flt.sum{}}},
    Named{[97, 100, 100, 46, 99, 108, 97, 115, 115], Prim.flt{Flt.add_class{}}},
    Named{[99, 108, 97, 115, 115, 105, 102, 121, 46, 111, 102], Prim.flt{Flt.classify_of{}}},
    Named{[99, 108, 97, 115, 115, 105, 102, 121, 46, 109, 97, 103], Prim.flt{Flt.classify_mag{}}},
    Named{[99, 108, 97, 115, 115, 105, 102, 121, 46, 115, 105, 103, 110], Prim.flt{Flt.classify_sign{}}},
    Named{[117, 110, 112, 97, 99, 107, 46, 115, 105, 103, 110], Prim.flt{Flt.unpack_sign{}}},
    Named{[117, 110, 112, 97, 99, 107, 46, 111, 102], Prim.flt{Flt.unpack_of{}}},
    Named{[117, 110, 112, 97, 99, 107], Prim.flt{Flt.unpack{}}},
    Named{[99, 108, 97, 115, 115, 105, 102, 121], Prim.flt{Flt.classify{}}},
    Named{[97, 100, 100], Prim.flt{Flt.add{}}},
    Named{[119, 105, 116, 104, 95, 95, 115, 105, 103, 110], Prim.flt{Flt.with_sign{}}},
    Named{[119, 105, 100, 116, 104], Prim.flt{Flt.width{}}},
    Named{[110, 101, 103], Prim.flt{Flt.neg{}}},
    Named{[115, 117, 98], Prim.flt{Flt.sub{}}},
    Named{[82, 101, 97, 108, 46, 109, 117, 108], Prim.flt{Flt.real_mul{}}},
    Named{[109, 117, 108, 46, 111, 102], Prim.flt{Flt.mul_of{}}},
    Named{[67, 108, 97, 115, 115, 46, 115, 105, 103, 110], Prim.flt{Flt.class_sign{}}},
    Named{[109, 117, 108, 46, 99, 108, 97, 115, 115], Prim.flt{Flt.mul_class{}}},
    Named{[109, 117, 108], Prim.flt{Flt.mul{}}},
    Named{[82, 101, 97, 108, 46, 100, 105, 118, 46, 111, 102], Prim.flt{Flt.real_div_of{}}},
    Named{[82, 101, 97, 108, 46, 100, 105, 118], Prim.flt{Flt.real_div{}}},
    Named{[100, 105, 118, 46, 111, 102], Prim.flt{Flt.div_of{}}},
    Named{[100, 105, 118, 46, 99, 108, 97, 115, 115], Prim.flt{Flt.div_class{}}},
    Named{[100, 105, 118], Prim.flt{Flt.div{}}},
    Named{[82, 101, 97, 108, 46, 115, 113, 114, 116, 46, 111, 102], Prim.flt{Flt.real_sqrt_of{}}},
    Named{[105, 115, 113, 114, 116, 46, 115, 116, 101, 112], Prim.flt{Flt.isqrt_step{}}},
    Named{[105, 115, 113, 114, 116], Prim.flt{Flt.isqrt{}}},
    Named{[82, 101, 97, 108, 46, 115, 113, 114, 116], Prim.flt{Flt.real_sqrt{}}},
    Named{[115, 113, 114, 116, 46, 110, 117, 109], Prim.flt{Flt.sqrt_num{}}},
    Named{[115, 113, 114, 116, 46, 99, 108, 97, 115, 115], Prim.flt{Flt.sqrt_class{}}},
    Named{[115, 113, 114, 116], Prim.flt{Flt.sqrt{}}},
    Named{[108, 115, 98], Prim.flt{Flt.lsb{}}},
    Named{[82, 101, 97, 108, 46, 105, 110, 116, 101, 103, 114, 97, 108, 46, 111, 102], Prim.flt{Flt.real_integral_of{}}},
    Named{[82, 101, 97, 108, 46, 105, 110, 116, 101, 103, 114, 97, 108], Prim.flt{Flt.real_integral{}}},
    Named{[105, 110, 116, 101, 103, 114, 97, 108, 46, 99, 108, 97, 115, 115], Prim.flt{Flt.integral_class{}}},
    Named{[105, 110, 116, 101, 103, 114, 97, 108], Prim.flt{Flt.integral{}}},
    Named{[99, 111, 110, 118, 101, 114, 116, 95, 95, 117], Prim.flt{Flt.convert_u{}}}]

def Names.float32() -> List<&2, Named>:
  [Named{[98, 105, 116, 115], Prim.flt{Flt.f32_bits{}}},
    Named{[110, 97, 110], Prim.flt{Flt.f32_nan{}}},
    Named{[99, 97, 110, 111, 110, 46, 105, 102], Prim.flt{Flt.f32_canon_if{}}},
    Named{[99, 97, 110, 111, 110], Prim.flt{Flt.f32_canon{}}},
    Named{[111, 117, 116], Prim.flt{Flt.f32_out{}}},
    Named{[97, 100, 100], Prim.flt{Flt.f32_add{}}},
    Named{[115, 117, 98], Prim.flt{Flt.f32_sub{}}},
    Named{[109, 117, 108], Prim.flt{Flt.f32_mul{}}},
    Named{[100, 105, 118], Prim.flt{Flt.f32_div{}}},
    Named{[115, 113, 114, 116], Prim.flt{Flt.f32_sqrt{}}},
    Named{[102, 108, 111, 111, 114], Prim.flt{Flt.f32_floor{}}},
    Named{[99, 101, 105, 108], Prim.flt{Flt.f32_ceil{}}},
    Named{[116, 114, 117, 110, 99], Prim.flt{Flt.f32_trunc{}}},
    Named{[99, 111, 110, 118, 101, 114, 116], Prim.flt{Flt.f32_convert{}}}]

def Names.shared() -> List<&2, Named>:
  [Named{[99, 97, 116], Prim.flt{Flt.sd_cat{}}},
    Named{[104, 105, 103, 104], Prim.flt{Flt.sd_high{}}},
    Named{[115, 112, 108, 105, 116], Prim.flt{Flt.sd_split{}}},
    Named{[105, 115, 95, 95, 122, 101, 114, 111], Prim.flt{Flt.sd_is_zero{}}},
    Named{[114, 101, 115, 105, 122, 101], Prim.flt{Flt.sd_resize{}}},
    Named{[109, 115, 98, 46, 103, 111], Prim.flt{Flt.sd_msb_go{}}},
    Named{[109, 115, 98], Prim.flt{Flt.sd_msb{}}},
    Named{[112, 117, 115, 104], Prim.flt{Flt.sd_push{}}},
    Named{[116, 111, 112], Prim.flt{Flt.sd_top{}}},
    Named{[105, 115, 95, 95, 111, 110, 101, 115], Prim.flt{Flt.sd_is_ones{}}},
    Named{[100, 105, 118, 109, 111, 100, 46, 102, 105, 110], Prim.flt{Flt.sd_divmod_fin{}}},
    Named{[100, 105, 118, 109, 111, 100, 46, 115, 104, 108], Prim.flt{Flt.sd_divmod_shl{}}},
    Named{[100, 105, 118, 109, 111, 100, 46, 114, 101, 99], Prim.flt{Flt.sd_divmod_rec{}}},
    Named{[100, 105, 118, 109, 111, 100], Prim.flt{Flt.sd_divmod{}}}]

def Maybe.if(c: Bool, a: Unit -> Maybe<&2, Prim>, b: Unit -> Maybe<&2, Prim>) -> Maybe<&2, Prim>:
  match c:
    case True{}:
      a(Unit{})
    case False{}:
      b(Unit{})

# a && b, where b is only looked at when a is True
def Bool.all(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      b(Unit{})
    case False{}:
      False{}

# whether the name k has the letters cs
def Name.has(k: List<&2, Word(8n)>, cs: List<&2, U32>) -> Bool:
  match k cs:
    case Nil{} Nil{}:
      True{}
    case Con{b, k2} Con{c, cs2}:
      Bool.all(U32.is_eq(Sd.Byte.to_u32(b), c), u => Name.has(k2, cs2))
    case _ _:
      False{}

def Names.find(ps: List<&2, Named>, +k: List<&2, Word(8n)>) -> Maybe<&2, Prim>:
  match ps:
    case Nil{}:
      None{}
    case Con{Named{cs, p}, rest}:
      Maybe.if(Name.has(k, cs), u => Some{p}, u => Names.find(rest, k))

# the primitive of ps whose name is the letters cs, and then k without them
def Names.after(cs: List<&2, U32>, k: List<&2, Word(8n)>, ps: Unit -> List<&2, Named>) -> Maybe<&2, Prim>:
  match cs k:
    case Nil{} k0:
      Names.find(ps(Unit{}), k0)
    case Con{c, cs2} Con{b, k2}:
      Maybe.if(U32.is_eq(Sd.Byte.to_u32(b), c), u => Names.after(cs2, k2, ps), u => None{})
    case _ Nil{}:
      None{}

def Guess.or(a: Maybe<&2, Prim>, b: Unit -> Maybe<&2, Prim>) -> Maybe<&2, Prim>:
  match a:
    case Some{p}:
      Some{p}
    case None{}:
      b(Unit{})

# the function of Base whose name is the letter c, and then k. Only the names of
# one type are built, and none for a def that is not one of Base
def Names.at_letter(+c: U32, +k: List<&2, Word(8n)>) -> Maybe<&2, Prim>:
  Maybe.if(U32.is_eq(c, 78), u => Names.after([97, 116, 46], k, u => Names.nat()), u =>
    Maybe.if(U32.is_eq(c, 85), u => Names.after([51, 50, 46], k, u => Names.u32()), u =>
      Maybe.if(U32.is_eq(c, 87), u => Guess.or(Names.after([111, 114, 100, 46], k, u => Names.word()), u => Names.after([97, 115, 109, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 50, 102, 95, 110, 117, 109, 95, 50, 102, 95, 102, 108, 111, 97, 116, 95, 51, 97, 95, 70, 108, 111, 97, 116, 46], k, u => Names.float())), u =>
        Maybe.if(U32.is_eq(c, 66), u => Names.after([111, 111, 108, 46], k, u => Names.bool()), u =>
          Maybe.if(U32.is_eq(c, 67), u => Names.after([109, 112, 46], k, u => Names.cmp()), u =>
            Maybe.if(U32.is_eq(c, 83), u => Guess.or(Names.after([104, 97, 114, 101, 100, 95, 50, 102, 95, 102, 51, 50, 95, 51, 97, 95, 70, 108, 111, 97, 116, 51, 50, 46], k, u => Names.float32()), u => Names.after([104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 51, 97, 95, 87, 111, 114, 100, 46], k, u => Names.shared())), u => None{}))))))

def Prim.named(k: List<&2, Word(8n)>) -> Maybe<&2, Prim>:
  match k:
    case Con{b, rest}:
      Names.at_letter(Sd.Byte.to_u32(b), rest)
    case Nil{}:
      None{}

# Bodies of any name
# ------------------

# the function on bytes, or the loop of one, whose body looks like b
def Prim.shaped(b: Bk.Term) -> Maybe<&2, Prim>:
  match b:
    case Bk.Term.Lam{_, Bk.Term.Lam{_, Bk.Term.App{_, Bk.Term.Ref{_}, Bk.Term.App{_, Bk.Term.App{_, Bk.Term.App{_, Bk.Term.Ref{_}, _}, Bk.Term.Var{_}}, Bk.Term.Var{_}}}}}:
      Some{Prim.byte_is_eq{}}
    case Bk.Term.Lam{_, Bk.Term.Tup{_, Bk.Term.Lab{_}, Bk.Term.Tup{_, Bk.Term.App{_, Bk.Term.App{_, Bk.Term.App{_, Bk.Term.Ref{_}, _}, _}, Bk.Term.Var{_}}, _}}}:
      Some{Prim.byte_to_u32{}}
    case Bk.Term.Prj{Bk.Term.Mat{_, Bk.Term.Prj{Bk.Term.Lam{_, Bk.Term.Mat{_, Bk.Term.App{_, Bk.Term.App{_, Bk.Term.App{_, Bk.Term.Ref{_}, _}, _}, Bk.Term.Var{_}}, _}}}, _}}:
      Some{Prim.byte_from_u32{}}
    case Bk.Term.Prj{Bk.Term.Mat{_, Bk.Term.Mat{_, Bk.Term.Lam{_, Bk.Term.Lam{_, Bk.Term.Tup{_, Bk.Term.Lab{_}, Bk.Term.Lab{_}}}}, _}, Bk.Term.Mat{_, Bk.Term.Prj{Bk.Term.Lam{_, Bk.Term.Mat{_, Bk.Term.Lam{_, Bk.Term.Prj{_}}, _}}}, _}}}:
      Some{Prim.word_low{}}
    case Bk.Term.Prj{Bk.Term.Mat{_, Bk.Term.Mat{_, Bk.Term.Lam{_, Bk.Term.Lam{_, Bk.Term.App{_, Bk.Term.Ref{_}, Bk.Term.Var{_}}}}, _}, Bk.Term.Mat{_, Bk.Term.Prj{Bk.Term.Lam{_, Bk.Term.Mat{_, Bk.Term.Lam{_, Bk.Term.Prj{_}}, _}}}, _}}}:
      Some{Prim.word_pad{}}
    case _:
      None{}

# which primitive a def with the body b may be. p: what its name says
def Prim.guess(p: Maybe<&2, Prim>, b: Bk.Term) -> Maybe<&2, Prim>:
  match p:
    case Some{p0}:
      Some{p0}
    case None{}:
      Prim.shaped(b)

# How a def is recognized
# -----------------------

def Flt.id(f: Flt) -> Nat:
  match f:
    case Flt.f32_bits{}:
      0n
    case Flt.lit_2143289344{}:
      1n
    case Flt.f32_nan{}:
      2n
    case Flt.f32_canon_if{}:
      3n
    case Flt.lit_2147483647{}:
      4n
    case Flt.lit_2139095041{}:
      5n
    case Flt.f32_canon{}:
      6n
    case Flt.f32_out{}:
      7n
    case Flt.sd_cat{}:
      8n
    case Flt.pack_of{}:
      9n
    case Flt.sd_high{}:
      10n
    case Flt.sd_split{}:
      11n
    case Flt.pack{}:
      12n
    case Flt.inf{}:
      13n
    case Flt.zero{}:
      14n
    case Flt.round_if{}:
      15n
    case Flt.sd_is_zero{}:
      16n
    case Flt.lit_2{}:
      17n
    case Flt.lit_65536{}:
      18n
    case Flt.offset{}:
      19n
    case Flt.bias{}:
      20n
    case Flt.emin{}:
      21n
    case Flt.sd_resize{}:
      22n
    case Flt.dir_is_up{}:
      23n
    case Flt.round_field{}:
      24n
    case Flt.inf_field{}:
      25n
    case Flt.round_bits{}:
      26n
    case Flt.round_up{}:
      27n
    case Flt.jam{}:
      28n
    case Flt.shr_jam_step{}:
      29n
    case Flt.shr_jam{}:
      30n
    case Flt.lit_3{}:
      31n
    case Flt.round_final{}:
      32n
    case Flt.round_wide{}:
      33n
    case Flt.normalize_if{}:
      34n
    case Flt.sd_msb_go{}:
      35n
    case Flt.sd_msb{}:
      36n
    case Flt.normalize{}:
      37n
    case Flt.round{}:
      38n
    case Flt.class_round{}:
      39n
    case Flt.real_resize{}:
      40n
    case Flt.sum_diff{}:
      41n
    case Flt.sum_signed{}:
      42n
    case Flt.sum_align{}:
      43n
    case Flt.sum_of{}:
      44n
    case Flt.sum{}:
      45n
    case Flt.add_class{}:
      46n
    case Flt.sd_push{}:
      47n
    case Flt.sd_top{}:
      48n
    case Flt.classify_of{}:
      49n
    case Flt.sd_is_ones{}:
      50n
    case Flt.classify_mag{}:
      51n
    case Flt.classify_sign{}:
      52n
    case Flt.unpack_sign{}:
      53n
    case Flt.unpack_of{}:
      54n
    case Flt.unpack{}:
      55n
    case Flt.classify{}:
      56n
    case Flt.add{}:
      57n
    case Flt.f32_add{}:
      58n
    case Flt.with_sign{}:
      59n
    case Flt.width{}:
      60n
    case Flt.neg{}:
      61n
    case Flt.sub{}:
      62n
    case Flt.f32_sub{}:
      63n
    case Flt.real_mul{}:
      64n
    case Flt.mul_of{}:
      65n
    case Flt.class_sign{}:
      66n
    case Flt.mul_class{}:
      67n
    case Flt.mul{}:
      68n
    case Flt.f32_mul{}:
      69n
    case Flt.real_div_of{}:
      70n
    case Flt.sd_divmod_fin{}:
      71n
    case Flt.sd_divmod_shl{}:
      72n
    case Flt.sd_divmod_rec{}:
      73n
    case Flt.sd_divmod{}:
      74n
    case Flt.real_div{}:
      75n
    case Flt.div_of{}:
      76n
    case Flt.div_class{}:
      77n
    case Flt.div{}:
      78n
    case Flt.f32_div{}:
      79n
    case Flt.real_sqrt_of{}:
      80n
    case Flt.isqrt_step{}:
      81n
    case Flt.isqrt{}:
      82n
    case Flt.real_sqrt{}:
      83n
    case Flt.sqrt_num{}:
      84n
    case Flt.sqrt_class{}:
      85n
    case Flt.sqrt{}:
      86n
    case Flt.f32_sqrt{}:
      87n
    case Flt.lsb{}:
      88n
    case Flt.real_integral_of{}:
      89n
    case Flt.real_integral{}:
      90n
    case Flt.integral_class{}:
      91n
    case Flt.integral{}:
      92n
    case Flt.f32_floor{}:
      93n
    case Flt.f32_ceil{}:
      94n
    case Flt.f32_trunc{}:
      95n
    case Flt.convert_u{}:
      96n
    case Flt.f32_convert{}:
      97n

def Prim.id(p: Prim) -> Nat:
  match p:
    case Prim.nat_add{}:
      0n
    case Prim.nat_sub{}:
      1n
    case Prim.nat_mul{}:
      2n
    case Prim.nat_double{}:
      3n
    case Prim.nat_cmp{}:
      4n
    case Prim.nat_is_eq{}:
      5n
    case Prim.nat_is_ne{}:
      6n
    case Prim.nat_is_lt{}:
      7n
    case Prim.nat_is_le{}:
      8n
    case Prim.nat_is_gt{}:
      9n
    case Prim.nat_is_ge{}:
      10n
    case Prim.nat_min{}:
      11n
    case Prim.nat_max{}:
      12n
    case Prim.word_cmp{}:
      13n
    case Prim.word_to_nat{}:
      14n
    case Prim.u32_add{}:
      15n
    case Prim.u32_sub{}:
      16n
    case Prim.u32_mul{}:
      17n
    case Prim.u32_and{}:
      18n
    case Prim.u32_or{}:
      19n
    case Prim.u32_xor{}:
      20n
    case Prim.u32_not{}:
      21n
    case Prim.u32_inc{}:
      22n
    case Prim.u32_shl{}:
      23n
    case Prim.u32_shr{}:
      24n
    case Prim.u32_shln{}:
      25n
    case Prim.u32_shrn{}:
      26n
    case Prim.u32_cmp{}:
      27n
    case Prim.u32_is_eq{}:
      28n
    case Prim.u32_is_ne{}:
      29n
    case Prim.u32_is_lt{}:
      30n
    case Prim.u32_is_le{}:
      31n
    case Prim.u32_is_gt{}:
      32n
    case Prim.u32_is_ge{}:
      33n
    case Prim.u32_is_zero{}:
      34n
    case Prim.u32_min{}:
      35n
    case Prim.u32_max{}:
      36n
    case Prim.u32_to_nat{}:
      37n
    case Prim.u32_from_nat{}:
      38n
    case Prim.byte_is_eq{}:
      39n
    case Prim.byte_from_u32{}:
      40n
    case Prim.byte_to_u32{}:
      41n
    case Prim.bool_not{}:
      42n
    case Prim.bool_and{}:
      43n
    case Prim.bool_or{}:
      44n
    case Prim.bool_xor{}:
      45n
    case Prim.bool_cmp{}:
      46n
    case Prim.bool_full_add{}:
      47n
    case Prim.bool_pick{}:
      48n
    case Prim.cmp_is_eq{}:
      49n
    case Prim.cmp_is_lt{}:
      50n
    case Prim.cmp_is_le{}:
      51n
    case Prim.cmp_is_gt{}:
      52n
    case Prim.cmp_is_ge{}:
      53n
    case Prim.word_zero{}:
      54n
    case Prim.word_not{}:
      55n
    case Prim.word_and{}:
      56n
    case Prim.word_or{}:
      57n
    case Prim.word_xor{}:
      58n
    case Prim.word_shl_put{}:
      59n
    case Prim.word_shl{}:
      60n
    case Prim.word_shr_pad{}:
      61n
    case Prim.word_shr{}:
      62n
    case Prim.word_cmp_fin{}:
      63n
    case Prim.word_inc{}:
      64n
    case Prim.word_adc{}:
      65n
    case Prim.word_add{}:
      66n
    case Prim.word_sub{}:
      67n
    case Prim.word_mul_go{}:
      68n
    case Prim.word_mul{}:
      69n
    case Prim.word_low{}:
      70n
    case Prim.word_pad{}:
      71n
    case Prim.u32_lit0{}:
      72n
    case Prim.word_shl_out_con{}:
      73n
    case Prim.word_shl_out{}:
      74n
    case Prim.u32_divmod_go_fin{}:
      75n
    case Prim.u32_divmod_go_shl{}:
      76n
    case Prim.u32_divmod_go_rec{}:
      77n
    case Prim.u32_divmod_go{}:
      78n
    case Prim.u32_div_fin{}:
      79n
    case Prim.u32_div_if{}:
      80n
    case Prim.u32_div{}:
      81n
    case Prim.u32_mod_fin{}:
      82n
    case Prim.u32_mod_if{}:
      83n
    case Prim.u32_mod{}:
      84n
    case Prim.nat_divmod_go{}:
      85n
    case Prim.nat_divmod{}:
      86n
    case Prim.u32_lit1{}:
      87n
    case Prim.u32_lit_5{}:
      88n
    case Prim.u32_lit_3{}:
      89n
    case Prim.u32_lit_f{}:
      90n
    case Prim.u32_lit_01{}:
      91n
    case Prim.bool_to_u32{}:
      92n
    case Prim.u32_log2_go{}:
      93n
    case Prim.u32_popcount{}:
      94n
    case Prim.u32_ctz{}:
      95n
    case Prim.u32_log2{}:
      96n
    case Prim.flt{f}:
      Nat.add(97n, Flt.id(f))

def Quan.is_eq(p: Bk.Quan, q: Bk.Quan) -> Bool:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

# whether a is the term b, which has no other forms than these
def Term.is_eq(a: Bk.Term, b: Bk.Term) -> Bool:
  match a b:
    case Bk.Term.Var{i} Bk.Term.Var{j}:
      Nat.is_eq(i, j)
    case Bk.Term.Ref{k} Bk.Term.Ref{l}:
      Sd.Name.is_eq(k, l)
    case Bk.Term.Ann{x, T} Bk.Term.Ann{y, U}:
      Bool.all(Term.is_eq(x, y), u => Term.is_eq(T, U))
    case Bk.Term.Let{p, v, f} Bk.Term.Let{q, w, g}:
      Bool.all(Quan.is_eq(p, q), u => Bool.all(Term.is_eq(v, w), u => Term.is_eq(f, g)))
    case Bk.Term.Lam{p, f} Bk.Term.Lam{q, g}:
      Bool.all(Quan.is_eq(p, q), u => Term.is_eq(f, g))
    case Bk.Term.App{p, f, x} Bk.Term.App{q, g, y}:
      Bool.all(Quan.is_eq(p, q), u => Bool.all(Term.is_eq(f, g), u => Term.is_eq(x, y)))
    case Bk.Term.Tup{p, x, y} Bk.Term.Tup{q, v, w}:
      Bool.all(Quan.is_eq(p, q), u => Bool.all(Term.is_eq(x, v), u => Term.is_eq(y, w)))
    case Bk.Term.Prj{h} Bk.Term.Prj{g}:
      Term.is_eq(h, g)
    case Bk.Term.Lab{k} Bk.Term.Lab{l}:
      Sd.Name.is_eq(k, l)
    case Bk.Term.Mat{k, h, m} Bk.Term.Mat{l, g, n}:
      Bool.all(Sd.Name.is_eq(k, l), u => Bool.all(Term.is_eq(h, g), u => Term.is_eq(m, n)))
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      True{}
    case _ _:
      False{}

# the names in the parts of the term t that run, in the order in which they come,
# then ns
def Term.names(t: Bk.Term, ns: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Ref{k}:
      Con{k, ns}
    case Bk.Term.Ann{x, _}:
      Term.names(x, ns)
    case Bk.Term.Let{_, v, f}:
      Term.names(v, Term.names(f, ns))
    case Bk.Term.Min{a, b}:
      Term.names(a, Term.names(b, ns))
    case Bk.Term.Lam{_, f}:
      Term.names(f, ns)
    case Bk.Term.App{Bk.Quan.Q0{}, f, _}:
      Term.names(f, ns)
    case Bk.Term.App{_, f, x}:
      Term.names(f, Term.names(x, ns))
    case Bk.Term.Tup{_, a, b}:
      Term.names(a, Term.names(b, ns))
    case Bk.Term.Prj{h}:
      Term.names(h, ns)
    case Bk.Term.Mat{_, h, m}:
      Term.names(h, Term.names(m, ns))
    case Bk.Term.Rwt{e, _, f}:
      Term.names(e, Term.names(f, ns))
    case _:
      ns

def Names.add.if(same: Bool, m: List<&2, Word(8n)>, ms: List<&2, List<&2, Word(8n)>>, more: Unit -> List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match same:
    case True{}:
      Con{m, ms}
    case False{}:
      Con{m, more(Unit{})}

# ms, with n at its end when ms does not have it
def Names.add(ms: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match ms:
    case Nil{}:
      [n]
    case Con{+m, +rest}:
      Names.add.if(Sd.Name.is_eq(m, n), m, rest, u => Names.add(rest, n))

# ms, with the names of ns that it does not have
def Names.join(ns: List<&2, List<&2, Word(8n)>>, ms: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ns:
    case Nil{}:
      ms
    case Con{n, rest}:
      Names.join(rest, Names.add(ms, n))

# Names up to where the root sits
# -------------------------------
#
# `bend -o` names each def and label by its path from the root file. From a root
# outside src/, a name of src/Wasm/shared/shared/num/float.bend has a prefix px
# before the name that the rows know. Prims reads the book through the Ren of px,
# which swaps the two. A book read through a Ren evaluates as the book does
# (proofs/rn_eval.bend), so the rows can stay as they are.

# a swap of each name of a with the name of b at its place
type Ren is Data:
  Ren{a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>}

def Ren.at(is_x: Bool, is_y: Bool, x: List<&2, Word(8n)>, y: List<&2, Word(8n)>, k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match is_x is_y:
    case True{} _:
      y
    case False{} True{}:
      x
    case False{} False{}:
      k

def Ren.go(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match a b:
    case Con{+x, as} Con{+y, bs}:
      Ren.at(Sd.Name.is_eq(k, x), Sd.Name.is_eq(k, y), x, y, Ren.go(as, bs, k))
    case _ _:
      k

def Ren.name(r: Ren, +k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match r:
    case Ren{a, b}:
      Ren.go(a, b, k)

def Ren.names(+r: Ren, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Ren.name(r, k), Ren.names(r, rest)}

# t with each name in it swapped by r
def Term.ren(+r: Ren, t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Var{i}:
      Bk.Term.Var{i}
    case Bk.Term.Ref{k}:
      Bk.Term.Ref{Ren.name(r, k)}
    case Bk.Term.Ann{x, T}:
      Bk.Term.Ann{Term.ren(r, x), Term.ren(r, T)}
    case Bk.Term.Let{q, v, f}:
      Bk.Term.Let{q, Term.ren(r, v), Term.ren(r, f)}
    case Bk.Term.Typ{q}:
      Bk.Term.Typ{Term.ren(r, q)}
    case Bk.Term.Min{a, b}:
      Bk.Term.Min{Term.ren(r, a), Term.ren(r, b)}
    case Bk.Term.All{q, A, B}:
      Bk.Term.All{q, Term.ren(r, A), Term.ren(r, B)}
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{q, Term.ren(r, f)}
    case Bk.Term.App{q, f, x}:
      Bk.Term.App{q, Term.ren(r, f), Term.ren(r, x)}
    case Bk.Term.Sig{q, A, B}:
      Bk.Term.Sig{q, Term.ren(r, A), Term.ren(r, B)}
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, Term.ren(r, a), Term.ren(r, b)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{Term.ren(r, h)}
    case Bk.Term.Enu{ks}:
      Bk.Term.Enu{Ren.names(r, ks)}
    case Bk.Term.Lab{k}:
      Bk.Term.Lab{Ren.name(r, k)}
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{Ren.name(r, k), Term.ren(r, h), Term.ren(r, m)}
    case Bk.Term.Efq{}:
      Bk.Term.Efq{}
    case Bk.Term.Eql{a, b, T}:
      Bk.Term.Eql{Term.ren(r, a), Term.ren(r, b), Term.ren(r, T)}
    case Bk.Term.Rfl{}:
      Bk.Term.Rfl{}
    case Bk.Term.Rwt{e, P, f}:
      Bk.Term.Rwt{Term.ren(r, e), Term.ren(r, P), Term.ren(r, f)}

def Names.has(ns: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{n, rest}:
      Bool.or(Sd.Name.is_eq(n, k), Names.has(rest, k))

# the labels that the terms of numbers and quantities are made of
def Ren.kept() -> List<&2, List<&2, Word(8n)>>:
  [Name.of([81, 48]), Name.of([81, 49]), Name.of([81, 50]), Pg.Program.name.unit(), Pg.Program.name.true(), Pg.Program.name.false(),
    Pg.Program.name.wnil(), Pg.Program.name.wcon(), Name.zero(), Name.succ(), Name.u32(), Name.tuple(), Name.lt(), Name.eq(), Name.gt(), Name.adc()]

# z is none of the names as and bs
def Ren.fresh(+z: List<&2, Word(8n)>, as: List<&2, List<&2, Word(8n)>>, bs: List<&2, List<&2, Word(8n)>>) -> Bool:
  Bool.not(Bool.or(Names.has(as, z), Names.has(bs, z)))

# a and b are as long, and no name of them comes twice or is one of Ren.kept
def Ren.ok.go(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{+x, +as} Con{+y, +bs}:
      Bool.all(Bool.and(Bool.not(Sd.Name.is_eq(x, y)), Bool.and(Ren.fresh(x, as, bs), Bool.and(Ren.fresh(y, as, bs), Bool.and(Bool.not(Names.has(Ren.kept(), x)), Bool.not(Names.has(Ren.kept(), y)))))), u => Ren.ok.go(as, bs))
    case _ _:
      False{}

# r is a swap, which keeps the labels of Ren.kept
def Ren.ok(r: Ren) -> Bool:
  match r:
    case Ren{a, b}:
      Ren.ok.go(a, b)

# the names that the rows know, of src/Wasm/shared/shared/num/float.bend
def Px.names() -> List<&2, List<&2, Word(8n)>>:
  [Name.fl_out_val(), Name.fl_out_nan(), Name.fl_dir_nearest(), Name.fl_dir_trunc(), Name.fl_dir_ceil(), Name.fl_dir_floor(),
    Name.fl_real(), Name.fl_class(), Name.fl_class_nan(), Name.fl_class_inf(), Name.fl_class_zero(), Name.fl_class_num()]

def Px.put(+px: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{List.append(&2, Word(8n), px, k), Px.put(px, rest)}

# the swap of the names that the rows know with these names after px
def Px.ren(px: List<&2, Word(8n)>) -> Ren:
  match px:
    case Nil{}:
      Ren{Nil{}, Nil{}}
    case Con{+c, +rest}:
      Ren{Px.names(), Px.put(Con{c, rest}, Px.names())}

def Name.starts(k: List<&2, Word(8n)>, cs: List<&2, U32>) -> Bool:
  match k cs:
    case _ Nil{}:
      True{}
    case Con{b, k2} Con{c, cs2}:
      Bool.all(U32.is_eq(Sd.Byte.to_u32(b), c), u => Name.starts(k2, cs2))
    case Nil{} _:
      False{}

def Px.cons(+b: Word(8n), m: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match m:
    case Some{p}:
      Some{Con{b, p}}
    case None{}:
      None{}

def Px.if(here: Bool, +b: Word(8n), more: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match here:
    case True{}:
      Some{Nil{}}
    case False{}:
      Px.cons(b, more)

def Px.here(+k: List<&2, Word(8n)>) -> Bool:
  Bool.or(Name.starts(k, [83, 104, 97, 114, 101, 100, 95, 50, 102, 95]), Name.starts(k, [87, 97, 115, 109, 95, 50, 102, 95]))

# the part of k before Shared/ or Wasm/
def Px.find(k: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match k:
    case Nil{}:
      None{}
    case Con{+b, +rest}:
      Px.if(Px.here(Con{b, rest}), b, Px.find(rest))

def Px.or(m: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match m:
    case Some{px}:
      px
    case None{}:
      Nil{}

# the prefix of the names of a book whose def k is: a guess, which only decides
# whether a row may fit
def Px.of(k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Px.or(Px.find(k))

def Px.when(same: Bool, m: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match same:
    case True{}:
      m
    case False{}:
      None{}

# k after the prefix px, when it has it
def Px.rest(px: List<&2, Word(8n)>, k: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match px k:
    case Nil{} _:
      Some{k}
    case Con{+a, px2} Con{+b, k2}:
      Px.when(Sd.Byte.is_eq(a, b), Px.rest(px2, k2))
    case Con{_, _} Nil{}:
      None{}

def Px.else(m: Maybe<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case Some{j}:
      j
    case None{}:
      k

# k without the prefix px, when it has it
def Px.strip(px: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Px.else(Px.rest(px, k), k)

def Fit.if(ok: Bool, p: Prim, us: List<&2, Prim>, ns: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, Fit>:
  match ok ns:
    case True{} Con{_, cs}:
      Some{Fit{p, us, cs}}
    case _ _:
      None{}

# the def with the body b as p, whose row is r. ns: the name of the def, and then
# those that b calls
def Row.fit(r: Row, p: Prim, +ns: List<&2, List<&2, Word(8n)>>, b: Bk.Term) -> Maybe<&2, Fit>:
  match r:
    case Row{us, v}:
      Fit.if(Term.is_eq(b, Pat.term(v, ns, Pg.Program.name.unit())), p, us, ns)

def Fit.when(ok: Bool, f: Fit) -> Maybe<&2, Fit>:
  match ok:
    case True{}:
      Some{f}
    case False{}:
      None{}

# m, with the names of the book for those that it calls, when r is a swap
def Fit.back(+r: Ren, m: Maybe<&2, Fit>) -> Maybe<&2, Fit>:
  match m:
    case Some{Fit{p, us, cs}}:
      Fit.when(Ren.ok(r), Fit{p, us, Ren.names(r, cs)})
    case None{}:
      None{}

# the def k with the body b as g, through the Ren of px: there the def has the
# name Ren.name(r, k) and the body Term.ren(r, b)
def Guess.fit(+px: List<&2, Word(8n)>, g: Maybe<&2, Prim>, +k: List<&2, Word(8n)>, b: Bk.Term) -> Maybe<&2, Fit>:
  match g:
    case Some{+p}:
      +r = Px.ren(px)
      +v = Term.ren(r, b)
      Fit.back(r, Row.fit(Prim.row(p), p, Names.join(Term.names(v, Nil{}), [Ren.name(r, k)]), v))
    case None{}:
      None{}

# what the body of the def d of the name k says, through the Ren of px
def Def.fit(+px: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Maybe<&2, Fit>:
  match d:
    case Some{Bk.Def{_, _, +b, _}}:
      Guess.fit(px, Prim.guess(Prim.named(Px.strip(px, k)), b), k, b)
    case None{}:
      None{}

# whether f says that its def is p; go: whether these defs are these primitives
def Fit.is(f: Maybe<&2, Fit>, p: Prim, go: List<&2, Prim> -> List<&2, List<&2, Word(8n)>> -> Bool) -> Bool:
  match f:
    case Some{Fit{q, us, cs}}:
      Bool.all(Nat.is_eq(Prim.id(q), Prim.id(p)), u => go(us, cs))
    case None{}:
      False{}

# whether the defs cs of t are the primitives us, through the Ren of px. n: how
# deep their calls go
def Prims.are(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, us: List<&2, Prim>, cs: List<&2, List<&2, Word(8n)>>) -> Bool:
  match n us cs:
    case _ Nil{} Nil{}:
      True{}
    case 1n++m Con{p, us2} Con{+c, cs2}:
      Bool.all(Fit.is(Def.fit(px, Nm.Trie.get(Bk.Def, c, t), c), p, vs => ds => Prims.are(px, m, t, vs, ds)), u => Prims.are(px, 1n+m, t, us2, cs2))
    case _ _ _:
      False{}

def Prim.if(ok: Bool, p: Prim) -> Maybe<&2, Prim>:
  match ok:
    case True{}:
      Some{p}
    case False{}:
      None{}

def Fit.prim(f: Maybe<&2, Fit>, go: List<&2, Prim> -> List<&2, List<&2, Word(8n)>> -> Bool) -> Maybe<&2, Prim>:
  match f:
    case Some{Fit{p, us, cs}}:
      Prim.if(go(us, cs), p)
    case None{}:
      None{}

# no primitive goes deeper than this: U32.div calls a def that calls a def, and so
# on, 12 with itself
def Prims.depth() -> Nat:
  18n

# what the def d of the name k is in the book t, through the Ren of px
def Def.prim(+px: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>) -> Maybe<&2, Prim>:
  Fit.prim(Def.fit(px, d, k), us => cs => Prims.are(px, Prims.depth(), t, us, cs))

# m, when the Ren of px is a swap
def Px.check(+px: List<&2, Word(8n)>, m: Maybe<&2, Prim>) -> Maybe<&2, Prim>:
  match m:
    case Some{p}:
      Prim.if(Ren.ok(Px.ren(px)), p)
    case None{}:
      None{}

# what the def k of the book t is, through the Ren of px
def Prims.at.px(+px: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> Maybe<&2, Prim>:
  Px.check(px, Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t))

# what the def k of the book t is
def Prims.at(+t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> Maybe<&2, Prim>:
  Prims.at.px(Px.of(k), t, k)
