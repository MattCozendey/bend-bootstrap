
# The diamond property, and confluence
# ------------------------------------

# a term that b and c both reach in one step
type Dia<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Dia{d: Bk.Term, pb: Th.Par<ds, b, d>, pc: Th.Par<ds, c, d>}

# the diamond property: two steps from one term meet in one step each
def diamond(+ds: List<&2, Bk.Def>, +a: Bk.Term, -b: Bk.Term, -c: Bk.Term, p: Th.Par<ds, a, b>, q: Th.Par<ds, a, c>) -> Dia<ds, b, c>:
  Dia{dev(ds, a), tri(ds, a, b, MP.Step.of(ds, a, b, p)), tri(ds, a, c, MP.Step.of(ds, a, c, q))}

# a term that b reaches in a run of steps and c in one step
type Strip<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Strip{d: Bk.Term, pb: Th.Pars<ds, b, d>, pc: Th.Par<ds, c, d>}

def Strip.pre(-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term, +m: Bk.Term, p: Th.Par<ds, b, m>, r: Strip<ds, m, c>) -> Strip<ds, b, c>:
  match r:
    case Strip{d, pb, pc}:
      Strip{d, Th.Pars.step{m, p, pb}, pc}

# the strip lemma (Lean: strip); a1 and b1 are a and b as values
def strip(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, ps: Th.Pars<ds, a, c>, h: Th.Par<ds, a, b>, +a1: Bk.Term, +b1: Bk.Term, +ea: {a == a1 : Bk.Term}, +eb: {b1 == b : Bk.Term}) -> Strip<ds, b, c>:
  match ps:
    case Th.Pars.refl{e}:
      Strip{b1, Th.Pars.refl{Equal.sym(Bk.Term, b1, b, eb)}, (%Equal.sym(Bk.Term, b1, b, eb) : Th.Par<ds, c, _>; %e : Th.Par<ds, _, b>; h)}
    case Th.Pars.step{+m, s, rest}:
      Strip.pre(ds, b, c, dev(ds, a1), (%Equal.cong(Bk.Term, Bk.Term, x => dev(ds, x), a, a1, ea) : Th.Par<ds, b, _>; tri(ds, a, b, MP.Step.of(ds, a, b, h))), (%Equal.cong(Bk.Term, Bk.Term, x => dev(ds, x), a, a1, ea) : Strip<ds, _, c>; strip(ds, m, dev(ds, a), c, rest, tri(ds, a, m, MP.Step.of(ds, a, m, s)), m, dev(ds, a1), {==}, Equal.sym(Bk.Term, dev(ds, a), dev(ds, a1), Equal.cong(Bk.Term, Bk.Term, x => dev(ds, x), a, a1, ea)))))

# a term that b and c both reach
type Join<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Join{d: Bk.Term, pb: Th.Pars<ds, b, d>, pc: Th.Pars<ds, c, d>}

def Join.of(-ds: List<&2, Bk.Def>, -m: Bk.Term, +d: Bk.Term, -c: Bk.Term, st: Strip<ds, m, d>, h2: Th.Pars<ds, c, d>) -> Join<ds, m, c>:
  match st:
    case Strip{+d2, pb, pc}:
      Join{d2, pb, P.trans(ds, c, d, d2, h2, P.one(ds, d, d2, pc))}

def Join.go(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, p: Th.Pars<ds, a, b>, w: Join<ds, a, c>, +a1: Bk.Term, +ea: {a == a1 : Bk.Term}) -> Join<ds, b, c>:
  match p w:
    case Th.Pars.refl{e} Join{d, h1, h2}:
      Join{d, (%e : Th.Pars<ds, _, d>; h1), h2}
    case Th.Pars.step{+m, s, rest} Join{+d, h1, h2}:
      Join.go(ds, m, b, c, rest, Join.of(ds, m, d, c, strip(ds, a, m, d, h1, s, a1, m, ea, {==}), h2), m, {==})

# confluence (Lean: confluent): two runs of steps from one term reach one term
def confluent(+ds: List<&2, Bk.Def>, +a: Bk.Term, -b: Bk.Term, +c: Bk.Term, p: Th.Pars<ds, a, b>, q: Th.Pars<ds, a, c>) -> Join<ds, b, c>:
  Join.go(ds, a, b, c, p, Join{c, q, Th.Pars.refl{{==}}}, a, {==})

def conv_trans.of(-ds: List<&2, Bk.Def>, -a: Bk.Term, -c: Bk.Term, -m1: Bk.Term, -m2: Bk.Term, j: Join<ds, m1, m2>, h1: Th.Pars<ds, a, m1>, h4: Th.Pars<ds, c, m2>) -> Th.Conv<ds, a, c>:
  match j:
    case Join{+d, h5, h6}:
      Th.Conv{d, P.trans(ds, a, m1, d, h1, h5), P.trans(ds, c, m2, d, h4, h6)}

# conversion is transitive (Lean: conv_trans)
def conv_trans(+ds: List<&2, Bk.Def>, -a: Bk.Term, +b: Bk.Term, -c: Bk.Term, x: Th.Conv<ds, a, b>, y: Th.Conv<ds, b, c>) -> Th.Conv<ds, a, c>:
  match x y:
    case Th.Conv{m1, h1, h2} Th.Conv{+m2, h3, h4}:
      conv_trans.of(ds, a, c, m1, m2, confluent(ds, b, m1, m2, h2, h3), h1, h4)
