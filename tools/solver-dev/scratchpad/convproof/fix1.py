import re
h=open('head.bend').read(); m=open('main.bend').read()
SC='~Sc: Nat -> M.Val -> Type'
h=h.replace('def Forced.if(stop: Bool, ds: List<&2, Bk.Def>, '+SC+', ','def Forced.if('+SC+', stop: Bool, ds: List<&2, Bk.Def>, ')
h=h.replace('def Forces(ds: List<&2, Bk.Def>, '+SC+', ','def Forces('+SC+', ds: List<&2, Bk.Def>, ')
h=h.replace('Forced.if(C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, v, log))), ds, Sc,','Forced.if(Sc, C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, v, log))), ds,')
h=h.replace('def Step(+ds: List<&2, Bk.Def>, '+SC+', ','def Step('+SC+', +ds: List<&2, Bk.Def>, ')
h=h.replace('def Parts(ds: List<&2, Bk.Def>, '+SC+', ','def Parts('+SC+', ds: List<&2, Bk.Def>, ')
h=h.replace('Step(ds, Sc, ns,','Step(Sc, ds, ns,')
m=m.replace('Step(ds, Sc, ns,','Step(Sc, ds, ns,').replace('Parts(ds, Sc, ns)','Parts(Sc, ds, ns)').replace('Forces(ds, Sc, ns, tb)','Forces(Sc, ds, ns, tb)')
m=m.replace('Forced.if(s1, ds, Sc,','Forced.if(Sc, s1, ds,').replace('Forced.if(s2, ds, Sc,','Forced.if(Sc, s2, ds,')
D='-ds: List<&2, Bk.Def>, '
m=m.replace('def wrap('+D+SC+', ','def wrap('+SC+', '+D).replace('wrap(ds, Sc, ns, l, a, b, x, y, rest, C.Todo','wrap(Sc, ds, ns, l, a, b, x, y, rest, C.Todo')
m=m.replace('def finish('+D+SC+', ','def finish('+SC+', '+D).replace('finish(ds, Sc, ns,','finish(Sc, ds, ns,')
m=m.replace('def pre('+D+SC+', -ns: Sh.Names, ~parts: Parts(Sc, ds, ns), ','def pre(~ds: List<&2, Bk.Def>, '+SC+', ~ns: Sh.Names, ~parts: Parts(Sc, ds, ns), ')
T='~ds: List<&2, Bk.Def>, '+SC+', ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~forces: Forces(Sc, ds, ns, tb), ~parts: Parts(Sc, ds, ns), '
m=m.replace('def all_conv(n: Nat, '+D+SC+', -ns: Sh.Names, +m: Nat, +tb: M.Table<T.Tm>, ~forces: Forces(Sc, ds, ns, tb), ~parts: Parts(Sc, ds, ns), ','def all_conv('+T+'n: Nat, +m: Nat, ')
m=m.replace('all_conv(p, ds, Sc, ns, m, tb, forces, parts, ','all_conv(ds, Sc, ns, tb, forces, parts, p, m, ')
m=m.replace('def same_conv('+D+SC+', -ns: Sh.Names, +m: Nat, +tb: M.Table<T.Tm>, ~forces: Forces(Sc, ds, ns, tb), ~parts: Parts(Sc, ds, ns), ','def same_conv('+T+'+m: Nat, ')
m=m.replace('all_conv(4000000000n, ds, Sc, ns, m, tb, forces, parts, ','all_conv(ds, Sc, ns, tb, forces, parts, 4000000000n, m, ')
open('head.bend','w').write(h); open('main.bend','w').write(m)
