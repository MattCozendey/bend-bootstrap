# Congruences
# -----------
#
# Runs of the parts of a term form are a run of the term, and conversions of the parts are a
# conversion of the term: one pair of lemmas for each term form.

def pars_typ(-ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, pa: Th.Pars<ds, a, a2>) -> Th.Pars<ds, Bk.Term.Typ{a}, Bk.Term.Typ{a2}>:
  Ps.typ_q(ds, a, a2, pa, a, {==})

def conv_typ(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +ay: Bk.Term, ca: Th.Conv<ds, ax, ay>) -> Th.Conv<ds, Bk.Term.Typ{ax}, Bk.Term.Typ{ay}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      Th.Conv{Bk.Term.Typ{am}, pars_typ(ds, ax, am, pax), pars_typ(ds, ay, am, pay)}

def pars_min(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b2}>:
  P.trans(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b}, Bk.Term.Min{a2, b2}, Ps.min_a(ds, b, a, a2, pa, a, {==}), Ps.min_b(ds, a2, b, b2, pb, b, {==}))

def conv_min(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.Min{ax, bx}, Bk.Term.Min{ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.Min{am, bm}, pars_min(ds, ax, bx, am, bm, pax, pbx), pars_min(ds, ay, by, am, bm, pay, pby)}

def pars_all(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.All{q, a, b}, Bk.Term.All{q, a2, b2}>:
  P.trans(ds, Bk.Term.All{q, a, b}, Bk.Term.All{q, a2, b}, Bk.Term.All{q, a2, b2}, Ps.all_A(ds, q, b, a, a2, pa, a, {==}), Ps.all_B(ds, q, a2, b, b2, pb, b, {==}))

def conv_all(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.All{q, ax, bx}, Bk.Term.All{q, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.All{q, am, bm}, pars_all(ds, q, ax, bx, am, bm, pax, pbx), pars_all(ds, q, ay, by, am, bm, pay, pby)}

def pars_sig(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.Sig{q, a, b}, Bk.Term.Sig{q, a2, b2}>:
  P.trans(ds, Bk.Term.Sig{q, a, b}, Bk.Term.Sig{q, a2, b}, Bk.Term.Sig{q, a2, b2}, Ps.sig_A(ds, q, b, a, a2, pa, a, {==}), Ps.sig_B(ds, q, a2, b, b2, pb, b, {==}))

def conv_sig(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.Sig{q, ax, bx}, Bk.Term.Sig{q, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.Sig{q, am, bm}, pars_sig(ds, q, ax, bx, am, bm, pax, pbx), pars_sig(ds, q, ay, by, am, bm, pay, pby)}

def pars_tup(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b2}>:
  P.trans(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b}, Bk.Term.Tup{q, a2, b2}, Ps.tup_a(ds, q, b, a, a2, pa, a, {==}), Ps.tup_b(ds, q, a2, b, b2, pb, b, {==}))

def conv_tup(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.Tup{q, ax, bx}, Bk.Term.Tup{q, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.Tup{q, am, bm}, pars_tup(ds, q, ax, bx, am, bm, pax, pbx), pars_tup(ds, q, ay, by, am, bm, pay, pby)}

def pars_app(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.App{q, a, b}, Bk.Term.App{q, a2, b2}>:
  P.trans(ds, Bk.Term.App{q, a, b}, Bk.Term.App{q, a2, b}, Bk.Term.App{q, a2, b2}, Ps.app_f(ds, q, b, a, a2, pa, a, {==}), Ps.app_x(ds, q, a2, b, b2, pb, b, {==}))

def conv_app(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.App{q, ax, bx}, Bk.Term.App{q, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.App{q, am, bm}, pars_app(ds, q, ax, bx, am, bm, pax, pbx), pars_app(ds, q, ay, by, am, bm, pay, pby)}

def pars_prj(-ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, pa: Th.Pars<ds, a, a2>) -> Th.Pars<ds, Bk.Term.Prj{a}, Bk.Term.Prj{a2}>:
  Ps.prj_h(ds, a, a2, pa, a, {==})

def conv_prj(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +ay: Bk.Term, ca: Th.Conv<ds, ax, ay>) -> Th.Conv<ds, Bk.Term.Prj{ax}, Bk.Term.Prj{ay}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      Th.Conv{Bk.Term.Prj{am}, pars_prj(ds, ax, am, pax), pars_prj(ds, ay, am, pay)}

def pars_mat(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.Mat{k, a, b}, Bk.Term.Mat{k, a2, b2}>:
  P.trans(ds, Bk.Term.Mat{k, a, b}, Bk.Term.Mat{k, a2, b}, Bk.Term.Mat{k, a2, b2}, Ps.mat_h(ds, k, b, a, a2, pa, a, {==}), Ps.mat_m(ds, k, a2, b, b2, pb, b, {==}))

def conv_mat(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.Mat{k, ax, bx}, Bk.Term.Mat{k, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.Mat{k, am, bm}, pars_mat(ds, k, ax, bx, am, bm, pax, pbx), pars_mat(ds, k, ay, by, am, bm, pay, pby)}

def pars_eql(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +c2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>, pc: Th.Pars<ds, c, c2>) -> Th.Pars<ds, Bk.Term.Eql{a, b, c}, Bk.Term.Eql{a2, b2, c2}>:
  P.trans(ds, Bk.Term.Eql{a, b, c}, Bk.Term.Eql{a2, b, c}, Bk.Term.Eql{a2, b2, c2}, Ps.eql_a(ds, b, c, a, a2, pa, a, {==}), P.trans(ds, Bk.Term.Eql{a2, b, c}, Bk.Term.Eql{a2, b2, c}, Bk.Term.Eql{a2, b2, c2}, Ps.eql_b(ds, a2, c, b, b2, pb, b, {==}), Ps.eql_T(ds, a2, b2, c, c2, pc, c, {==})))

def conv_eql(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +bx: Bk.Term, +cx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, +cy: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>, cc: Th.Conv<ds, cx, cy>) -> Th.Conv<ds, Bk.Term.Eql{ax, bx, cx}, Bk.Term.Eql{ay, by, cy}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          match cc:
            case Th.Conv{+cm, pcx, pcy}:
              Th.Conv{Bk.Term.Eql{am, bm, cm}, pars_eql(ds, ax, bx, cx, am, bm, cm, pax, pbx, pcx), pars_eql(ds, ay, by, cy, am, bm, cm, pay, pby, pcy)}

def pars_rwt(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +c2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>, pc: Th.Pars<ds, c, c2>) -> Th.Pars<ds, Bk.Term.Rwt{a, b, c}, Bk.Term.Rwt{a2, b2, c2}>:
  P.trans(ds, Bk.Term.Rwt{a, b, c}, Bk.Term.Rwt{a2, b, c}, Bk.Term.Rwt{a2, b2, c2}, Ps.rwt_e(ds, b, c, a, a2, pa, a, {==}), P.trans(ds, Bk.Term.Rwt{a2, b, c}, Bk.Term.Rwt{a2, b2, c}, Bk.Term.Rwt{a2, b2, c2}, Ps.rwt_P(ds, a2, c, b, b2, pb, b, {==}), Ps.rwt_f(ds, a2, b2, c, c2, pc, c, {==})))

def conv_rwt(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +bx: Bk.Term, +cx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, +cy: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>, cc: Th.Conv<ds, cx, cy>) -> Th.Conv<ds, Bk.Term.Rwt{ax, bx, cx}, Bk.Term.Rwt{ay, by, cy}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          match cc:
            case Th.Conv{+cm, pcx, pcy}:
              Th.Conv{Bk.Term.Rwt{am, bm, cm}, pars_rwt(ds, ax, bx, cx, am, bm, cm, pax, pbx, pcx), pars_rwt(ds, ay, by, cy, am, bm, cm, pay, pby, pcy)}
