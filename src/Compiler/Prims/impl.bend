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
# Prims.of looks only at the names of the tables below: those of Base, and those
# of src/Shared/shared.bend, which a book writes after the path from its main
# file, as in ../Shared/shared:Byte.is_eq.

# Types
# -----

# named after its def: word_shl_put is Word.shl.put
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

# the term of a def's body, in fewer cells
type Pat is Data:
  # the term t
  Pat.is{t: Bk.Term}
  # the def itself (0n), or the i-th of those that it calls
  Pat.def{i: Nat}
  # n λs
  Pat.lam{q: Bk.Quan, n: Nat, f: Pat}
  Pat.app{q: Bk.Quan, f: Pat, x: Pat}
  # f applied at quantity 1 to the variable i
  Pat.on{f: Pat, i: Nat}
  Pat.ann{x: Pat, T: Pat}
  # the constructor k with its fields
  Pat.con1{k: List<&2, Word(8n)>, a: Pat}
  Pat.con2{k: List<&2, Word(8n)>, a: Pat, b: Pat}
  # a match on a Nat, on a Bool, and on a type whose only constructor k has n
  # fields; q: the quantity of the fields
  Pat.nat{q: Bk.Quan, z: Pat, s: Pat}
  Pat.bool{f: Pat, t: Pat}
  Pat.one{k: List<&2, Word(8n)>, n: Nat, q: Bk.Quan, h: Pat}
  # a case of a match, and the parts of the kernel's matches
  Pat.case{k: List<&2, Word(8n)>, n: Nat, q: Bk.Quan, h: Pat, m: Pat}
  Pat.prj{h: Pat}
  Pat.mat{k: List<&2, Word(8n)>, h: Pat, m: Pat}

# the def p: k is its name without the start that its table has, us are the
# defs that it calls, which come before it, and v is its body
type Row is Data:
  Row{k: List<&2, U32>, p: Prim, us: List<&2, Prim>, v: Pat}

# a table, and how the names of its defs start: Bool. Nat.is__
type Part is Data:
  Part{k: List<&2, U32>, rs: List<&2, Row>}

# the def k of the book is p, whose number is i
type Known is Data:
  Known{i: Nat, p: Prim, k: List<&2, Word(8n)>}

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
    case Pat.con1{k, a}:
      Term.pair(Bk.Term.Lab{k}, Term.pair(Pat.term(a, ns, unit), Bk.Term.Lab{unit}))
    case Pat.con2{k, a, b}:
      Term.pair(Bk.Term.Lab{k}, Term.pair(Pat.term(a, ns, unit), Term.pair(Pat.term(b, ns, unit), Bk.Term.Lab{unit})))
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

# Tables
# ------

def Pat.var(i: Nat) -> Pat:
  Pat.is{Bk.Term.Var{i}}

def Pat.bit(b: Bool) -> Pat:
  Pat.is{Pg.Program.bit(b)}

def Pat.con0(k: List<&2, Word(8n)>) -> Pat:
  Pat.is{Term.ctor(k)}

def Table.bool() -> List<&2, Row>:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +x0 = Pat.var(0n)
  +f1 = {Pat.def{1n} : Pat}
  +true = Pat.bit(True{})
  +false = Pat.bit(False{})
  +eq = Pat.con0(Name.eq())
  +tuple = Name.tuple()
  +xor = {Pat.on{Pat.on{f1, 1n}, 0n} : Pat}
  [Row{[110, 111, 116], Prim.bool_not{}, [], Pat.bool{true, false}},
    Row{[97, 110, 100], Prim.bool_and{}, [], Pat.bool{Pat.lam{q1, 1n, false}, Pat.lam{q1, 1n, x0}}},
    Row{[111, 114], Prim.bool_or{}, [], Pat.bool{Pat.lam{q1, 1n, x0}, Pat.lam{q1, 1n, true}}},
    Row{[120, 111, 114], Prim.bool_xor{}, [Prim.bool_not{}], Pat.bool{Pat.lam{q1, 1n, x0}, Pat.lam{q1, 1n, Pat.on{f1, 0n}}}},
    Row{[99, 109, 112], Prim.bool_cmp{}, [], Pat.bool{Pat.bool{eq, Pat.con0(Name.lt())}, Pat.bool{Pat.con0(Name.gt()), eq}}},
    Row{[102, 117, 108, 108, 95, 95, 97, 100, 100], Prim.bool_full_add{}, [Prim.bool_xor{}, Prim.bool_and{}, Prim.bool_not{}, Prim.bool_or{}],
      Pat.bool{
        Pat.lam{q2, 2n, Pat.con2{tuple, xor, Pat.on{Pat.on{Pat.def{2n}, 1n}, 0n}}},
        Pat.lam{q2, 2n, Pat.con2{tuple, Pat.app{q1, Pat.def{3n}, xor}, Pat.on{Pat.on{Pat.def{4n}, 1n}, 0n}}}}},
    Row{[112, 105, 99, 107], Prim.bool_pick{}, [],
      Pat.lam{Bk.Quan.Q0{}, 1n, Pat.bool{Pat.lam{q1, 2n, x0}, Pat.lam{q1, 2n, Pat.var(1n)}}}}]

# a for the constructor k, and b for any other one
def Pat.if(k: List<&2, Word(8n)>, a: Pat, b: Pat) -> Pat:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  Pat.prj{Pat.case{k, 0n, q1, a, Pat.lam{q1, 2n, b}}}

def Table.cmp() -> List<&2, Row>:
  +true = Pat.bit(True{})
  +false = Pat.bit(False{})
  +lt = Name.lt()
  +gt = Name.gt()
  [Row{[101, 113], Prim.cmp_is_eq{}, [], Pat.if(Name.eq(), true, false)},
    Row{[108, 116], Prim.cmp_is_lt{}, [], Pat.if(lt, true, false)},
    Row{[108, 101], Prim.cmp_is_le{}, [], Pat.if(gt, false, true)},
    Row{[103, 116], Prim.cmp_is_gt{}, [], Pat.if(gt, true, false)},
    Row{[103, 101], Prim.cmp_is_ge{}, [], Pat.if(lt, false, true)}]

def Table.nat() -> List<&2, Row>:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +x0 = Pat.var(0n)
  +me = {Pat.def{0n} : Pat}
  +zero = Pat.con0(Name.zero())
  +succ = Name.succ()
  +rec = {Pat.on{Pat.on{me, 1n}, 0n} : Pat}
  +zero1 = {Pat.lam{q2, 1n, zero} : Pat}
  +succ_x0 = {Pat.con1{succ, x0} : Pat}
  +succ_rec = {Pat.con1{succ, Pat.app{q2, Pat.app{q2, me, Pat.var(1n)}, x0}} : Pat}
  [Row{[100, 111, 117, 98, 108, 101], Prim.nat_double{}, [], Pat.nat{q1, zero, Pat.con1{succ, Pat.con1{succ, Pat.on{me, 0n}}}}},
    Row{[97, 100, 100], Prim.nat_add{}, [], Pat.nat{q1, Pat.lam{q1, 1n, x0}, Pat.lam{q1, 1n, Pat.con1{succ, rec}}}},
    Row{[115, 117, 98], Prim.nat_sub{}, [], Pat.nat{q2, Pat.lam{q1, 1n, zero}, Pat.nat{q1, succ_x0, rec}}},
    Row{[109, 117, 108], Prim.nat_mul{}, [Prim.nat_add{}],
      Pat.nat{q1, zero1, Pat.lam{q2, 1n, Pat.app{q1, Pat.on{Pat.def{1n}, 0n}, Pat.app{q2, Pat.on{me, 1n}, x0}}}}},
    Row{[99, 109, 112], Prim.nat_cmp{}, [],
      Pat.nat{q1, Pat.nat{q1, Pat.con0(Name.eq()), Pat.con0(Name.lt())}, Pat.nat{q1, Pat.con0(Name.gt()), rec}}},
    Row{[109, 105, 110], Prim.nat_min{}, [], Pat.nat{q2, zero1, Pat.nat{q2, zero, succ_rec}}},
    Row{[109, 97, 120], Prim.nat_max{}, [], Pat.nat{q2, Pat.lam{q2, 1n, x0}, Pat.nat{q2, succ_x0, succ_rec}}}]

# x => y => f1(f2(x, y))
def Pat.after() -> Pat:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  Pat.lam{q1, 2n, Pat.app{q1, Pat.def{1n}, Pat.on{Pat.on{Pat.def{2n}, 1n}, 0n}}}

# x => y => f1(f2(f3(x, y)))
def Pat.after2() -> Pat:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  Pat.lam{q1, 2n, Pat.app{q1, Pat.def{1n}, Pat.app{q1, Pat.def{2n}, Pat.on{Pat.on{Pat.def{3n}, 1n}, 0n}}}}

def Table.nat_is() -> List<&2, Row>:
  +after = Pat.after()
  [Row{[101, 113], Prim.nat_is_eq{}, [Prim.cmp_is_eq{}, Prim.nat_cmp{}], after},
    Row{[110, 101], Prim.nat_is_ne{}, [Prim.bool_not{}, Prim.cmp_is_eq{}, Prim.nat_cmp{}], Pat.after2()},
    Row{[108, 116], Prim.nat_is_lt{}, [Prim.cmp_is_lt{}, Prim.nat_cmp{}], after},
    Row{[108, 101], Prim.nat_is_le{}, [Prim.cmp_is_le{}, Prim.nat_cmp{}], after},
    Row{[103, 116], Prim.nat_is_gt{}, [Prim.cmp_is_gt{}, Prim.nat_cmp{}], after},
    Row{[103, 101], Prim.nat_is_ge{}, [Prim.cmp_is_ge{}, Prim.nat_cmp{}], after}]

# Word.adc and Word.adc.con are one def, whose fifth argument says which one:
# one of these labels
def Name.adc() -> List<&2, Word(8n)>:
  Name.of([87, 111, 114, 100, 46, 97, 100, 99])

def Name.adc_con() -> List<&2, Word(8n)>:
  Name.of([87, 111, 114, 100, 46, 97, 100, 99, 46, 99, 111, 110])

def Pat.adc(+wcon: List<&2, Word(8n)>, wnil: Pat, true: Pat, false: Pat) -> Pat:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +efq = {Pat.is{Bk.Term.Efq{}} : Pat}
  +me = {Pat.def{0n} : Pat}
  +adc_name = Name.adc()
  +adc = Pat.con0(adc_name)
  +con = Name.adc_con()
  +word = {Pat.is{Bk.Term.Ref{Name.word()}} : Pat}
  +rec = {Pat.on{Pat.on{Pat.on{me, 5n}, 3n}, 1n} : Pat}
  +to_con = {Pat.con1{con, adc} : Pat}
  +add = {Pat.on{Pat.def{1n}, 4n} : Pat}
  +c = Pat.var(0n)
  +word_succ = {Pat.app{q1, word, Pat.con1{Name.succ(), Pat.var(5n)}} : Pat}
  Pat.lam{q1, 5n, Pat.on{Pat.on{Pat.on{Pat.on{Pat.on{Pat.prj{
    Pat.case{adc_name, 0n, q1,
      Pat.lam{q1, 5n, Pat.on{Pat.on{Pat.on{Pat.on{Pat.on{
        Pat.nat{q2, Pat.lam{q1, 4n, wnil}, Pat.one{wcon, 2n, q2, Pat.one{wcon, 2n, q2, Pat.bool{
          Pat.lam{q1, 1n, Pat.ann{Pat.app{q1, Pat.app{q1, Pat.app{q1, rec, false}, to_con}, Pat.app{q2, Pat.app{q2, add, Pat.var(2n)}, c}}, word_succ}},
          Pat.lam{q1, 1n, Pat.ann{Pat.app{q1, Pat.app{q1, Pat.app{q1, rec, true}, to_con}, Pat.app{q2, Pat.app{q2, add, Pat.on{Pat.def{2n}, 2n}}, c}}, word_succ}}}}}},
        4n}, 3n}, 2n}, 1n}, 0n}},
      Pat.mat{con, Pat.prj{Pat.one{adc_name, 0n, q1, Pat.mat{Pg.Program.name.unit(),
        Pat.lam{q1, 5n, Pat.on{Pat.one{Name.tuple(), 2n, q1, Pat.con2{wcon, Pat.var(1n),
          Pat.ann{Pat.on{Pat.app{q1, Pat.on{Pat.on{Pat.on{Pat.on{me, 6n}, 5n}, 4n}, 3n}, adc}, 0n}, Pat.on{word, 6n}}}}, 0n}}, efq}}}, efq}}},
    0n}, 4n}, 3n}, 2n}, 1n}}

# Word.add and Word.sub; b: the two Bools that Word.adc gets
def Pat.sum(+b: Pat) -> Pat:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  Pat.lam{q1, 3n, Pat.ann{
    Pat.app{q1, Pat.app{q1, Pat.app{q1, Pat.on{Pat.on{Pat.on{Pat.def{1n}, 2n}, 1n}, 0n}, b}, Pat.con0(Name.adc())}, b},
    Pat.on{Pat.is{Bk.Term.Ref{Name.word()}}, 2n}}}

# a match on a Word(1n+p) whose first bit is False (f) or True (t)
def Pat.head(wcon: List<&2, Word(8n)>, f: Pat, t: Pat) -> Pat:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +unit = Pg.Program.name.unit()
  +efq = {Pat.is{Bk.Term.Efq{}} : Pat}
  Pat.prj{Pat.mat{wcon, Pat.prj{Pat.bool{Pat.prj{Pat.lam{q1, 1n, Pat.mat{unit, f, efq}}}, Pat.prj{Pat.lam{q1, 1n, Pat.mat{unit, t, efq}}}}}, efq}}

def Pat.mul_go(wcon: List<&2, Word(8n)>) -> Pat:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +rec = {Pat.app{q2, Pat.on{Pat.on{Pat.app{q2, Pat.def{0n}, Pat.var(4n)}, 3n}, 2n}, Pat.on{Pat.on{Pat.def{1n}, 4n}, 1n}} : Pat}
  add = {Pat.on{Pat.on{Pat.on{Pat.def{2n}, 4n}, 0n}, 1n} : Pat}
  Pat.lam{q2, 1n, Pat.nat{q2, Pat.lam{q1, 1n, Pat.lam{q2, 1n, Pat.lam{q1, 1n, Pat.var(0n)}}},
    Pat.head(wcon, Pat.lam{q2, 1n, Pat.lam{q1, 1n, Pat.on{rec, 0n}}}, Pat.lam{q2, 1n, Pat.lam{q1, 1n, Pat.app{q1, rec, add}}})}}

def Table.word() -> List<&2, Row>:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +x0 = Pat.var(0n)
  +me = {Pat.def{0n} : Pat}
  +f1 = {Pat.def{1n} : Pat}
  +true = Pat.bit(True{})
  +false = Pat.bit(False{})
  +wcon = Pg.Program.name.wcon()
  +wnil = Pat.con0(Pg.Program.name.wnil())
  +lt = Name.lt()
  +eq = Name.eq()
  +gt = Name.gt()
  +nil1 = {Pat.lam{q1, 1n, wnil} : Pat}
  +nil2 = {Pat.lam{q1, 2n, wnil} : Pat}
  +rec1 = {Pat.on{Pat.on{me, 1n}, 0n} : Pat}
  +rec2 = {Pat.on{Pat.on{me, 2n}, 0n} : Pat}
  +heads = {Pat.on{Pat.on{f1, 3n}, 1n} : Pat}
  +tails = {Pat.on{Pat.on{Pat.on{me, 4n}, 2n}, 0n} : Pat}
  +both = {Pat.nat{q1, nil2, Pat.one{wcon, 2n, q1, Pat.one{wcon, 2n, q1, Pat.con2{wcon, heads, tails}}}} : Pat}
  +double = {Pat.app{q1, f1, rec1} : Pat}
  [Row{[122, 101, 114, 111], Prim.word_zero{}, [], Pat.nat{q1, wnil, Pat.con2{wcon, false, Pat.on{me, 0n}}}},
    Row{[110, 111, 116], Prim.word_not{}, [Prim.bool_not{}], Pat.nat{q1, nil1, Pat.one{wcon, 2n, q1, Pat.con2{wcon, Pat.on{f1, 1n}, rec2}}}},
    Row{[97, 110, 100], Prim.word_and{}, [Prim.bool_and{}], both},
    Row{[111, 114], Prim.word_or{}, [Prim.bool_or{}], both},
    Row{[120, 111, 114], Prim.word_xor{}, [Prim.bool_xor{}], both},
    Row{[115, 104, 108, 46, 112, 117, 116], Prim.word_shl_put{}, [],
      Pat.nat{q1, nil2, Pat.lam{q1, 1n, Pat.one{wcon, 2n, q1, Pat.con2{wcon, Pat.var(2n), Pat.on{Pat.on{Pat.on{me, 3n}, 1n}, 0n}}}}}},
    Row{[115, 104, 108], Prim.word_shl{}, [Prim.word_shl_put{}],
      Pat.nat{q1, nil1, Pat.one{wcon, 2n, q1, Pat.con2{wcon, false, Pat.on{Pat.on{Pat.on{f1, 2n}, 1n}, 0n}}}}},
    Row{[115, 104, 114, 46, 112, 97, 100], Prim.word_shr_pad{}, [],
      Pat.nat{q1, Pat.lam{q1, 1n, Pat.con2{wcon, false, x0}}, Pat.one{wcon, 2n, q1, Pat.con2{wcon, Pat.var(1n), rec2}}}},
    Row{[115, 104, 114], Prim.word_shr{}, [Prim.word_shr_pad{}], Pat.nat{q1, nil1, Pat.one{wcon, 2n, q1, Pat.on{Pat.on{f1, 2n}, 0n}}}},
    Row{[99, 109, 112, 46, 102, 105, 110], Prim.word_cmp_fin{}, [Prim.bool_cmp{}],
      Pat.lam{q1, 2n, Pat.prj{Pat.case{lt, 0n, q1, Pat.con0(lt),
        Pat.case{eq, 0n, q1, Pat.on{Pat.on{f1, 1n}, 0n}, Pat.case{gt, 0n, q1, Pat.con0(gt), Pat.is{Bk.Term.Efq{}}}}}}}},
    Row{[99, 109, 112], Prim.word_cmp{}, [Prim.word_cmp_fin{}],
      Pat.nat{q1, Pat.lam{q1, 2n, Pat.con0(eq)}, Pat.one{wcon, 2n, q1, Pat.one{wcon, 2n, q1, Pat.app{q1, heads, tails}}}}},
    Row{[105, 110, 99], Prim.word_inc{}, [], Pat.nat{q1, nil1, Pat.head(wcon, Pat.con2{wcon, true, x0}, Pat.con2{wcon, false, rec1})}},
    Row{[97, 100, 99, 46, 103, 114, 111, 117, 112], Prim.word_adc{}, [Prim.bool_full_add{}, Prim.bool_not{}], Pat.adc(wcon, wnil, true, false)},
    Row{[97, 100, 100], Prim.word_add{}, [Prim.word_adc{}], Pat.sum(false)},
    Row{[115, 117, 98], Prim.word_sub{}, [Prim.word_adc{}], Pat.sum(true)},
    Row{[109, 117, 108, 46, 103, 111], Prim.word_mul_go{}, [Prim.word_shl{}, Prim.word_add{}], Pat.mul_go(wcon)},
    Row{[109, 117, 108], Prim.word_mul{}, [Prim.word_mul_go{}, Prim.word_zero{}],
      Pat.lam{q2, 1n, Pat.lam{q1, 2n, Pat.app{q1, Pat.app{q2, Pat.on{Pat.on{Pat.app{q2, f1, Pat.var(2n)}, 2n}, 1n}, x0}, Pat.on{Pat.def{2n}, 2n}}}}},
    Row{[116, 111, 95, 95, 110, 97, 116], Prim.word_to_nat{}, [Prim.nat_double{}],
      Pat.nat{q2, Pat.lam{q1, 1n, Pat.con0(Name.zero())}, Pat.head(wcon, double, Pat.con1{Name.succ(), double})}}]

def Table.u32() -> List<&2, Row>:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +me = {Pat.def{0n} : Pat}
  +f1 = {Pat.def{1n} : Pat}
  +u32 = Name.u32()
  +n32 = {Pat.is{Term.nat(32n, Bk.Term.Lab{Name.succ()}, Bk.Term.Lab{Pg.Program.name.unit()})} : Pat}
  +word = {Pat.app{q1, f1, n32} : Pat}
  +word1 = {Pat.on{word, 0n} : Pat}
  +word2 = {Pat.on{Pat.on{word, 1n}, 0n} : Pat}
  +one = {Pat.one{u32, 1n, q1, Pat.con1{u32, word1}} : Pat}
  +two = {Pat.one{u32, 1n, q1, Pat.one{u32, 1n, q1, Pat.con1{u32, word2}}} : Pat}
  +times = {Pat.lam{q2, 1n, Pat.nat{q1, Pat.var(0n), Pat.app{q1, f1, Pat.on{Pat.on{me, 1n}, 0n}}}} : Pat}
  [Row{[108, 105, 116, 48], Prim.u32_lit0{}, [], Pat.con1{u32, Pat.is{Pg.Program.word(32n, Word.zero(32n))}}},
    Row{[105, 110, 99], Prim.u32_inc{}, [Prim.word_inc{}], one},
    Row{[115, 104, 108], Prim.u32_shl{}, [Prim.word_shl{}], one},
    Row{[115, 104, 114], Prim.u32_shr{}, [Prim.word_shr{}], one},
    Row{[110, 111, 116], Prim.u32_not{}, [Prim.word_not{}], one},
    Row{[102, 114, 111, 109, 95, 95, 110, 97, 116], Prim.u32_from_nat{}, [Prim.u32_lit0{}, Prim.u32_inc{}],
      Pat.nat{q1, f1, Pat.app{q1, Pat.def{2n}, Pat.on{me, 0n}}}},
    Row{[116, 111, 95, 95, 110, 97, 116], Prim.u32_to_nat{}, [Prim.word_to_nat{}], Pat.one{u32, 1n, q1, word1}},
    Row{[97, 100, 100], Prim.u32_add{}, [Prim.word_add{}], two},
    Row{[115, 117, 98], Prim.u32_sub{}, [Prim.word_sub{}], two},
    Row{[97, 110, 100], Prim.u32_and{}, [Prim.word_and{}], two},
    Row{[111, 114], Prim.u32_or{}, [Prim.word_or{}], two},
    Row{[120, 111, 114], Prim.u32_xor{}, [Prim.word_xor{}], two},
    Row{[109, 117, 108], Prim.u32_mul{}, [Prim.word_mul{}],
      Pat.one{u32, 1n, q1, Pat.one{u32, 1n, q1, Pat.con1{u32, Pat.on{Pat.on{Pat.app{q2, f1, n32}, 1n}, 0n}}}}},
    Row{[115, 104, 108, 110], Prim.u32_shln{}, [Prim.u32_shl{}], times},
    Row{[115, 104, 114, 110], Prim.u32_shrn{}, [Prim.u32_shr{}], times},
    Row{[99, 109, 112], Prim.u32_cmp{}, [Prim.word_cmp{}], Pat.one{u32, 1n, q1, Pat.one{u32, 1n, q1, word2}}}]

def Table.u32_is() -> List<&2, Row>:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +after = Pat.after()
  [Row{[101, 113], Prim.u32_is_eq{}, [Prim.cmp_is_eq{}, Prim.u32_cmp{}], after},
    Row{[110, 101], Prim.u32_is_ne{}, [Prim.bool_not{}, Prim.cmp_is_eq{}, Prim.u32_cmp{}], Pat.after2()},
    Row{[108, 116], Prim.u32_is_lt{}, [Prim.cmp_is_lt{}, Prim.u32_cmp{}], after},
    Row{[108, 101], Prim.u32_is_le{}, [Prim.cmp_is_le{}, Prim.u32_cmp{}], after},
    Row{[103, 116], Prim.u32_is_gt{}, [Prim.cmp_is_gt{}, Prim.u32_cmp{}], after},
    Row{[103, 101], Prim.u32_is_ge{}, [Prim.cmp_is_ge{}, Prim.u32_cmp{}], after},
    Row{[122, 101, 114, 111], Prim.u32_is_zero{}, [Prim.u32_is_eq{}, Prim.u32_lit0{}],
      Pat.lam{q1, 1n, Pat.app{q1, Pat.on{Pat.def{1n}, 0n}, Pat.def{2n}}}}]

# the functions of U32 that call one of U32.is_*
def Table.u32_pick() -> List<&2, Row>:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +q2 = {Bk.Quan.Q2{} : Bk.Quan}
  +u32 = Name.u32()
  +a = {Pat.con1{u32, Pat.var(1n)} : Pat}
  +b = {Pat.con1{u32, Pat.var(0n)} : Pat}
  +pick = {Pat.app{q1, Pat.app{Bk.Quan.Q0{}, Pat.def{1n}, Pat.is{Bk.Term.Ref{u32}}}, Pat.app{q1, Pat.app{q1, Pat.def{2n}, a}, b}} : Pat}
  [Row{[109, 105, 110], Prim.u32_min{}, [Prim.bool_pick{}, Prim.u32_is_lt{}],
      Pat.one{u32, 1n, q2, Pat.one{u32, 1n, q2, Pat.app{q1, Pat.app{q1, pick, a}, b}}}},
    Row{[109, 97, 120], Prim.u32_max{}, [Prim.bool_pick{}, Prim.u32_is_lt{}],
      Pat.one{u32, 1n, q2, Pat.one{u32, 1n, q2, Pat.app{q1, Pat.app{q1, pick, b}, a}}}}]

# the functions of src/Shared/shared.bend
def Table.shared() -> List<&2, Row>:
  +q1 = {Bk.Quan.Q1{} : Bk.Quan}
  +me = {Pat.def{0n} : Pat}
  +f1 = {Pat.def{1n} : Pat}
  +succ = {Bk.Term.Lab{Name.succ()} : Bk.Term}
  +unit = {Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}
  +n8 = {Pat.is{Term.nat(8n, succ, unit)} : Pat}
  +u32 = Name.u32()
  +wcon = Pg.Program.name.wcon()
  +copy = {Pat.lam{q1, 1n, Pat.one{wcon, 2n, q1, Pat.con2{wcon, Pat.var(1n), Pat.on{Pat.on{Pat.on{me, 3n}, 2n}, 0n}}}} : Pat}
  +byte = {Pat.on{Pat.app{q1, Pat.app{q1, f1, n8}, Pat.is{Term.nat(24n, succ, unit)}}, 0n} : Pat}
  [Row{[87, 111, 114, 100, 46, 108, 111, 119], Prim.word_low{}, [], Pat.nat{q1, Pat.lam{q1, 2n, Pat.con0(Pg.Program.name.wnil())}, copy}},
    Row{[87, 111, 114, 100, 46, 112, 97, 100], Prim.word_pad{}, [Prim.word_zero{}], Pat.nat{q1, Pat.lam{q1, 2n, Pat.on{f1, 1n}}, copy}},
    Row{[66, 121, 116, 101, 46, 102, 114, 111, 109, 95, 95, 117, 51, 50], Prim.byte_from_u32{}, [Prim.word_low{}], Pat.one{u32, 1n, q1, byte}},
    Row{[66, 121, 116, 101, 46, 116, 111, 95, 95, 117, 51, 50], Prim.byte_to_u32{}, [Prim.word_pad{}], Pat.lam{q1, 1n, Pat.con1{u32, byte}}},
    Row{[66, 121, 116, 101, 46, 105, 115, 95, 95, 101, 113], Prim.byte_is_eq{}, [Prim.cmp_is_eq{}, Prim.word_cmp{}],
      Pat.lam{q1, 2n, Pat.app{q1, f1, Pat.on{Pat.on{Pat.app{q1, Pat.def{2n}, n8}, 1n}, 0n}}}}]

def Table.parts() -> List<&2, Part>:
  [Part{[66, 111, 111, 108, 46], Table.bool()},
    Part{[67, 109, 112, 46, 105, 115, 95, 95], Table.cmp()},
    Part{[78, 97, 116, 46], Table.nat()},
    Part{[78, 97, 116, 46, 105, 115, 95, 95], Table.nat_is()},
    Part{[87, 111, 114, 100, 46], Table.word()},
    Part{[85, 51, 50, 46], Table.u32()},
    Part{[85, 51, 50, 46, 105, 115, 95, 95], Table.u32_is()},
    Part{[85, 51, 50, 46], Table.u32_pick()}]

# How a def is recognized
# -----------------------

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

# a and b are the same term of one of the forms that a body has
def Term.is_eq(a: Bk.Term, b: Bk.Term) -> Bool:
  match a b:
    case Bk.Term.Var{i} Bk.Term.Var{j}:
      Nat.is_eq(i, j)
    case Bk.Term.Ref{k} Bk.Term.Ref{l}:
      Sd.Name.is_eq(k, l)
    case Bk.Term.Ann{x, T} Bk.Term.Ann{y, U}:
      Term.is_eq(x, y) && Term.is_eq(T, U)
    case Bk.Term.Lam{p, f} Bk.Term.Lam{q, g}:
      Quan.is_eq(p, q) && Term.is_eq(f, g)
    case Bk.Term.App{p, f, x} Bk.Term.App{q, g, y}:
      Quan.is_eq(p, q) && Term.is_eq(f, g) && Term.is_eq(x, y)
    case Bk.Term.Tup{p, x, y} Bk.Term.Tup{q, u, v}:
      Quan.is_eq(p, q) && Term.is_eq(x, u) && Term.is_eq(y, v)
    case Bk.Term.Prj{h} Bk.Term.Prj{g}:
      Term.is_eq(h, g)
    case Bk.Term.Lab{k} Bk.Term.Lab{l}:
      Sd.Name.is_eq(k, l)
    case Bk.Term.Mat{k, h, m} Bk.Term.Mat{l, g, n}:
      Sd.Name.is_eq(k, l) && Term.is_eq(h, g) && Term.is_eq(m, n)
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      True{}
    case _ _:
      False{}

def Known.find.if(hit: Bool, k: List<&2, Word(8n)>, rest: Unit -> Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match hit:
    case True{}:
      Some{k}
    case False{}:
      rest(Unit{})

# the name of the def with the number i
def Known.find(ks: List<&2, Known>, +i: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      None{}
    case Con{Known{j, _, k}, rest}:
      Known.find.if(Nat.is_eq(j, i), k, u => Known.find(rest, i))

def Known.names.con(k: Maybe<&2, List<&2, Word(8n)>>, ns: Maybe<&2, List<&2, List<&2, Word(8n)>>>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match k ns:
    case Some{k0} Some{ns0}:
      Some{Con{k0, ns0}}
    case _ _:
      None{}

# the names of the defs us, when all of them are known
def Known.names(us: List<&2, Prim>, +ks: List<&2, Known>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match us:
    case Nil{}:
      Some{Nil{}}
    case Con{p, rest}:
      Known.names.con(Known.find(ks, Prim.id(p)), Known.names(rest, ks))

# b is the body v of the def n that calls the defs ns
def Pat.fits(v: Pat, b: Bk.Term, n: List<&2, Word(8n)>, ns: Maybe<&2, List<&2, List<&2, Word(8n)>>>, unit: List<&2, Word(8n)>) -> Bool:
  match ns:
    case Some{ns0}:
      Term.is_eq(b, Pat.term(v, Con{n, ns0}, unit))
    case None{}:
      False{}

def Known.if(ok: Bool, +p: Prim, n: List<&2, Word(8n)>, ks: List<&2, Known>) -> List<&2, Known>:
  match ok:
    case True{}:
      Con{Known{Prim.id(p), p, n}, ks}
    case False{}:
      ks

# ks, with the def d when it is p, which calls the defs us and has the body v
def Known.add(d: Maybe<&2, Bk.Def>, p: Prim, us: List<&2, Prim>, v: Pat, unit: List<&2, Word(8n)>, +ks: List<&2, Known>) -> List<&2, Known>:
  match d:
    case Some{Bk.Def{+n, _, b, _}}:
      Known.if(Pat.fits(v, b, n, Known.names(us, ks), unit), p, n, ks)
    case None{}:
      ks

# ks, with the defs of the table rs that t has: the defs of the book whose names
# start as those of the table, by the rest of their names
def Table.known(rs: List<&2, Row>, +t: Nm.Trie<Bk.Def>, +unit: List<&2, Word(8n)>, ks: List<&2, Known>) -> List<&2, Known>:
  match rs:
    case Nil{}:
      ks
    case Con{Row{k, p, us, v}, rest}:
      Table.known(rest, t, unit, Known.add(Nm.Trie.get(Bk.Def, Name.of(k), t), p, us, v, unit, ks))

# the defs of t whose names start with k, by the rest of their names
def Defs.at(k: List<&2, Word(8n)>, t: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  match k:
    case Nil{}:
      t
    case Con{b, rest}:
      Defs.at(rest, Nm.Trie.down(Bk.Def, 8n, b, t))

# ks, with the defs of the tables ps that t has
def Parts.known(ps: List<&2, Part>, +t: Nm.Trie<Bk.Def>, +unit: List<&2, Word(8n)>, ks: List<&2, Known>) -> List<&2, Known>:
  match ps:
    case Nil{}:
      ks
    case Con{Part{k, rs}, rest}:
      Parts.known(rest, t, unit, Table.known(rs, Defs.at(Name.of(k), t), unit, ks))

def File.known(s: Nm.Trie<Bk.Def>, c: Nm.Trie<Bk.Def>, rs: List<&2, Row>, unit: List<&2, Word(8n)>, ks: List<&2, Known>, rest: Unit -> List<&2, Known>) -> List<&2, Known>:
  match s c:
    case Nm.Trie.node{v, lo, hi} _:
      Table.known(rs, Nm.Trie.node{v, lo, hi}, unit, ks)
    case Nm.Trie.empty{} Nm.Trie.node{_, _, _}:
      ks
    case Nm.Trie.empty{} Nm.Trie.empty{}:
      rest(Unit{})

# ks, with the defs of the table rs that the files with the path s have, among
# the defs t whose names start with a part of a path. i: the bits up to the next
# letter; c: what ends a path
def Files.known(t: Nm.Trie<Bk.Def>, i: Nat, +s: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +rs: List<&2, Row>, +unit: List<&2, Word(8n)>, +ks: List<&2, Known>) -> List<&2, Known>:
  match t i:
    case Nm.Trie.empty{} _:
      ks
    case Nm.Trie.node{v, +lo, +hi} 0n:
      +t0 = {Nm.Trie.node{v, lo, hi} : Nm.Trie<Bk.Def>}
      File.known(Defs.at(s, t0), Defs.at(c, t0), rs, unit, ks, u => Files.known(hi, 7n, s, c, rs, unit, Files.known(lo, 7n, s, c, rs, unit, ks)))
    case Nm.Trie.node{_, lo, hi} 1n++p:
      Files.known(hi, p, s, c, rs, unit, Files.known(lo, p, s, c, rs, unit, ks))

def Known.prims(ks: List<&2, Known>) -> Nm.Trie<Prim>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Known{_, p, k}, rest}:
      Nm.Trie.set(Prim, k, Some{p}, Known.prims(rest))

# the primitives among the defs t of a book, by their names
def Prims.of(+t: Nm.Trie<Bk.Def>) -> Nm.Trie<Prim>:
  # Shared/shared: ../ :
  +s = Name.of([83, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 51, 97, 95])
  up = Name.of([95, 50, 101, 95, 46, 95, 50, 102, 95])
  c = Name.of([95, 51, 97, 95])
  +rs = Table.shared()
  +unit = Pg.Program.name.unit()
  Known.prims(Files.known(Defs.at(up, t), 0n, s, c, rs, unit, Table.known(rs, Defs.at(s, t), unit, Parts.known(Table.parts(), t, unit, Nil{}))))
