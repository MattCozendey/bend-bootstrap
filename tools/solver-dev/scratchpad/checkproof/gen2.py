import sys
sys.path.insert(0, "/tmp/claude-0/s/032191005486/scratchpad/checkproof")
from lib import *
out = []
ID = ", ~id: Ident(ns)"
T1 = "Ck.Val.t1()"; QS = "Ck.Val.quans()"
# Ann
job = infer("T.Tm.Ann{x, A}")
clx = f"K.and.l({clo('x')}, {clo('A')}, cl)"; clA = f"K.and.r({clo('x')}, {clo('A')}, cl)"
LA = lazy("A")
fin = f"lg2 => px => ({lazy_scoped('A', clA)}, {from_lazy('Bk.Term.Ann{'+bk('x')+', '+bk('A')+'}', 'A', clA, 'Th.Typed.ann{'+bk('x')+', pT, '+to_lazy(bk('x'), 'A', clA, 'px')+', {==}}')})"
inner = then(job, has(bk('x'), LA), go('p', check('x', LA), 'lg1'), f"ih2(lg1, (ok, ({clx}, {lazy_scoped('A', clA)})))", f"l2 => Ck.Res.ty{{{LA}, l2}}", fin)
outer = then(job, has(bk('A'), T1), go('p', check('A', T1), 'log'), f"ih1(log, (ok, ({clA}, t1_in(ns, {SZ}))))", f"l1 => Ck.Res.then({go('p', check('x', LA), 'l1')}, l2 => Ck.Res.ty{{{LA}, l2}})", f"lg1 => pT => {inner}")
out.append("# Th.Typed.ann\n" + lemma("infer_ann", ID, "+c: Ck.Scope, +x: T.Tm, +A: T.Tm", job, [("ih1", ih(check('A', T1))), ("ih2", ih(check('x', LA)))], f"  match pre:\n    case (+ok, +cl):\n      {outer}"))
# Typ
job = infer("T.Tm.Typ{q}")
body = then(job, has(bk('q'), QS), go('p', check('q', QS), 'log'), f"ih1(log, (ok, (cl, quans_in(ns, {SZ}))))", f"l1 => Ck.Res.ty{{{T1}, l1}}", f"lg1 => pq => (t1_in(ns, {SZ}), Th.Typed.typ{{{bk('q')}, pq, {{==}}, {{==}}}})")
out.append("# Th.Typed.typ\n" + lemma("infer_typ", "", "+c: Ck.Scope, +q: T.Tm", job, [("ih1", ih(check('q', QS)))], f"  match pre:\n    case (ok, cl):\n      {body}"))
# Min
job = infer("T.Tm.Min{a, b}")
cla = f"K.and.l({clo('a')}, {clo('b')}, cl)"; clb = f"K.and.r({clo('a')}, {clo('b')}, cl)"
inner = then(job, has(bk('b'), QS), go('p', check('b', QS), 'lg1'), f"ih2(lg1, (ok, ({clb}, quans_in(ns, {SZ}))))", f"l2 => Ck.Res.ty{{{QS}, l2}}", f"lg2 => pb => (quans_in(ns, {SZ}), Th.Typed.min{{{bk('a')}, {bk('b')}, pa, pb, {{==}}, {{==}}}})")
outer = then(job, has(bk('a'), QS), go('p', check('a', QS), 'log'), f"ih1(log, (ok, ({cla}, quans_in(ns, {SZ}))))", f"l1 => Ck.Res.then({go('p', check('b', QS), 'l1')}, l2 => Ck.Res.ty{{{QS}, l2}})", f"lg1 => pa => {inner}")
out.append("# Th.Typed.min\n" + lemma("infer_min", "", "+c: Ck.Scope, +a: T.Tm, +b: T.Tm", job, [("ih1", ih(check('a', QS))), ("ih2", ih(check('b', QS)))], f"  match pre:\n    case (+ok, +cl):\n      {outer}"))
# Enu
job = infer("T.Tm.Enu{ks}")
out.append("# Th.Typed.enu\n" + lemma("infer_enu", "", "-c: Ck.Scope, ks: List<&2, T.Label>", job, [], f"  (t2_in(ns, {SZ}), Th.Typed.enu{{Mn.Labels.back(ns, ks), {{==}}, {{==}}}})"))
# Eql
job = infer("T.Tm.Eql{a, b, A}")
ab = f"Bool.and({clo('a')}, {clo('b')})"
cla = f"K.and.l({clo('a')}, {clo('b')}, K.and.l({ab}, {clo('A')}, cl))"; clb = f"K.and.r({clo('a')}, {clo('b')}, K.and.l({ab}, {clo('A')}, cl))"; clA = f"K.and.r({ab}, {clo('A')}, cl)"
LA = lazy("A")
T2 = "Ck.Val.t2()"
fin = f"lg3 => pb => (t2_in(ns, {SZ}), Th.Typed.eql{{{bk('a')}, {bk('b')}, {bk('A')}, pA, {to_lazy(bk('a'), 'A', clA, 'pa')}, {to_lazy(bk('b'), 'A', clA, 'pb')}, {{==}}, {{==}}}})"
n3 = f"l3 => Ck.Res.ty{{{T2}, l3}}"
i2 = then(job, has(bk('b'), LA), go('p', check('b', LA), 'lg2'), f"ih3(lg2, (ok, ({clb}, {lazy_scoped('A', clA)})))", n3, fin)
n2 = lambda lg: f"Ck.Res.then({go('p', check('b', LA), lg)}, {n3})"
i1 = then(job, has(bk('a'), LA), go('p', check('a', LA), 'lg1'), f"ih2(lg1, (ok, ({cla}, {lazy_scoped('A', clA)})))", f"l2 => {n2('l2')}", f"lg2 => pa => {i2}")
outer = then(job, has(bk('A'), T1), go('p', check('A', T1), 'log'), f"ih1(log, (ok, ({clA}, t1_in(ns, {SZ}))))", f"l1 => Ck.Res.then({go('p', check('a', LA), 'l1')}, l2 => {n2('l2')})", f"lg1 => pA => {i1}")
out.append("# Th.Typed.eql\n" + lemma("infer_eql", ID, "+c: Ck.Scope, +a: T.Tm, +b: T.Tm, +A: T.Tm", job, [("ih1", ih(check('A', T1))), ("ih2", ih(check('a', LA))), ("ih3", ih(check('b', LA)))], f"  match pre:\n    case (+ok, +cl):\n      {outer}"))
pre = '''# written by scratchpad/checkproof/gen2.py: the cases of infer that only go on

def t1_in(-ns: Sh.Names, -l: Nat) -> V.Val.Scoped(ns, l, Ck.Val.t1()):
  ((Unit{}, Unit{}), Unit{})

def t2_in(-ns: Sh.Names, -l: Nat) -> V.Val.Scoped(ns, l, Ck.Val.t2()):
  ((Unit{}, Unit{}), Unit{})

def quans_in(-ns: Sh.Names, -l: Nat) -> V.Val.Scoped(ns, l, Ck.Val.quans()):
  (Unit{}, Unit{})

'''
splice("/home/user/bend-bootstrap/src/Solver/Terms/proofs/check.bend", "# Infer: the forms that only go on\n# ---------------------------------", pre + "\n".join(out))
