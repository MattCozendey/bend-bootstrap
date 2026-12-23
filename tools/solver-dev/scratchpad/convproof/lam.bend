
def lams_lin(q: Bk.Quan) -> {Th.Quan.lams_as(Th.Quan.lin(q), q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# a λ reduces to the λ of its quantity as conversion sees it
def pars_lam(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +m: Bk.Term, pf: Th.Pars<ds, f, m>) -> Th.Pars<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{Th.Quan.lin(q), m}>:
  P.trans(ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{q, m}, Bk.Term.Lam{Th.Quan.lin(q), m}, Ps.lam_f(ds, q, f, m, pf, f, {==}), P.one(ds, Bk.Term.Lam{q, m}, Bk.Term.Lam{Th.Quan.lin(q), m}, Th.Par.lam{q, Th.Quan.lin(q), m, m, P.refl(ds, m), lams_lin(q), {==}, {==}}))

# two λs convert when their bodies do and their quantities are one as conversion sees them
def conv_lam(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +g: Bk.Term, e: {Th.Quan.is_eq(Th.Quan.lin(q), Th.Quan.lin(p)) == True{} : Bool}, c: Th.Conv<ds, f, g>) -> Th.Conv<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{p, g}>:
  match c:
    case Th.Conv{+m, pf, pg}:
      Th.Conv{Bk.Term.Lam{Th.Quan.lin(q), m}, pars_lam(ds, q, f, m, pf), (%Equal.sym(Bk.Quan, Th.Quan.lin(q), Th.Quan.lin(p), Sp.quan_same(Th.Quan.lin(q), Th.Quan.lin(p), e)) : Th.Pars<ds, Bk.Term.Lam{p, g}, Bk.Term.Lam{_, m}>; pars_lam(ds, p, g, m, pg))}

