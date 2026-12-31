# once: lane_enter.bend with the way without frames (lane_comes.bend)
import re
p='src/Targets/Spirv/Build/proofs/lane_enter.bend'; s=open(p).read()
def one(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:120]); s=s.replace(a,b)
one('import ./lane_room_test.bend as Rx\n','import ./lane_room_test.bend as Rx\nimport ./lane_comes.bend as Co\nimport ./lane_ruled.bend as Ru\nimport ./lane_quiets.bend as Qu\nimport ./lanes_last.bend as La\nimport ../../../../Compiler/Native/proofs/checked_passes.bend as Pc\n')
# what is given of the functions
one('Gc.And(Gc.And(Gc.Le(Gc.Tree.count(xs), Nu.n40()), Gc.Le(x, 24n)), Gc.And(Ak.Pure(xs), Ak.Pure(zs))))','Gc.And(Gc.And(Gc.Le(Gc.Tree.count(xs), Nu.n40()), Gc.Le(x, 24n)), Gc.And(Ak.Pure(xs), Gc.And(Ak.Pure(zs), Ru.Stills(Qu.Collectors(), fs)))))')
one('  (_, (_, (_, p))) = g\n  p\n','  (_, (_, (_, (p, _)))) = g\n  p\n\ndef given.still(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, g: Given(y, fs, x, xs, zs)) -> Ru.Stills(Qu.Collectors(), fs):\n  (_, (_, (_, (_, p)))) = g\n  p\n')
one('((_, +hx), (+pure, +pz))) = given','((_, +hx), (+pure, (+pz, _)))) = given')
# the continuations
HE='Ss.Here{m, r, g, new, old}'
one('# from the lane l on, p steps are left','''# the function f with the code c comes to the lane l, from h, at once or by the collector, and there it goes on as c0. No frame is made
def Came(+fs: List<&2, Nt.Fun>, +us: Words(), +far: Maybe<&2, Nat>, +n: Nat, +f: Nt.Fn, +c: Nt.Ins, +c0: Nt.Ins, +ws: Words(), +h: Ss.Here, +p: Nat, +ws2: Words(), +l: Ss.Here) -> Data:
  Gc.And(Gc.Alt(Gc.And({n == p : Nat}, Gc.And({ws == ws2 : Words()}, {h == l : Ss.Here})), Pc.Passes(La.Frames.only(Nil{}), n, c, ws, State(us, far, h), fs, P.Stop{p, f, ws2, State(us, far, l)})), Co.Tested(c, c0, ws2, State(us, far, l)))

# from the lane l on, p steps are left''')
one('+n: Nat, +m0: Nat, +c: Nt.Ins, +c0: Nt.Ins, -G: Data) -> Type:','+n: Nat, +m0: Nat, +f: Nt.Fn, +c: Nt.Ins, +c0: Nt.Ins, -G: Data) -> Type:')
one('fs) == Nt.Ins.run(p, c0, ws2, State(us, far, l), fs) : Nt.Res} -> (@+h','fs) == Nt.Ins.run(p, c0, ws2, State(us, far, l), fs) : Nt.Res} -> Came(fs, us, far, n, f, c, c0, ws, '+HE+', p, ws2, l) -> (@+h')
s=re.sub(r'(go: Goes\(.*?, 1n\+a), B\.Head',r'\1, f, B.Head',s); s=s.replace('ws, n, m0, D.Fun.body(','ws, n, m0, f, D.Fun.body(')
s=re.sub(r'(full: \(@\+s: Nt\.State -> \{Nt\.Ins\.run\((\w+(?:\+p)?), (B\.Head\.ins\(a, f, n0, c0\)|D\.Fun\.body\(Sl\.Fun\.of\(m0, f, n0, c0\)\)), ws, (Lm\.St\(m, r, Fa\.Eng\(far, g\), us\)), fs\) == Nt\.Res\.ret\{Nt\.Status\.memory\(\), s\} : Nt\.Res\}) -> G\)',r'\1 -> Co.Stopped(fs, \2, \3, ws, \4, s) -> G)',s)
print(s.count('Co.Stopped('))
# the proofs
i=s.index('def goes.pass('); hd=s[i:s.index(', +h: P.Stop, k:',i)]; k=s.index('# after the collection: e is its end')
S0='Lm.St(m, r, Fa.Eng(far, g), us)'; S2='Lm.St(m2, r2, Fa.Eng(far, g2), us)'; LIM='Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}'
ES='Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])'; LS='Lq.Ls(ws, 1n+a, f, Nil{})'; COL='Nt.Fn.rt{Sl.Rt.collect(n0)}'
words=f'some.words(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{{}}), m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, {{==}}, len)'
test=f'Rx.room.test(m, r, Fa.Eng(far, g), us, a, ws, True{{}}, fits, yes)'; code=f'code.is({COL}, 2n+n0, Lq.Code.all(n0), {LS}, fs, fc, Lx.len.two(ws, n0, Nt.Wd.num{{1n+a}}, Nt.Wd.hdr{{0n, f}}, len))'
new='''# the test of the room at the lane, which has it
def tested(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +room: Gc.Regs.room(r, 1n+a)) -> Co.Tested(B.Head.ins(a, f, n0, c0), c0, ws, Lm.St(m, r, g, us)):
  Inr{('''+LIM.replace('Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, ','Nt.Test.lt{}, (Nt.Exp.reg{Nt.Reg.lim()}, (')+f', (Nt.Ins.jump{{{COL}, {ES}}}, ({{==}}, Rx.room.test(m, r, g, us, a, ws, False{{}}, fits, no.lt(m, r, g, us, n0, a, f, c0, ws, fs, room)))))))}}\n\n'
new+=hd.replace('def goes.pass(','def goes.came(')+f''') -> Came(fs, us, far, 2n+p, f, B.Head.ins(a, f, n0, c0), c0, ws, {HE}, p, ws2, Ss.Here{{m2, r2, g2, Nil{{}}, cs}}):
  ((+fine, _), _) = given
  (_, (+side2, (+room2, (_, (+len2, _))))) = rd
  +l2 = {{Equal.trans(Nat, Nv.Wds.length(ws2), Gc.Tree.count(xs), n0, len2, en) : {{Nv.Wds.length(ws2) == n0 : Nat}}}}
  (Inr{{Co.asks(1n+p, {LIM}, {COL}, {ES}, c0, ws, {S0}, fs, P.Stop{{p, f, ws2, {S2}}}, {LS}, {test}, {words},
    (Lq.Code.all(n0), ({code}, (False{{}}, Co.collects(1n+p, n0, {LS}, {S0}, fs, given.still(y, fs, x, xs, zs, given), p, f, ws2, {S2}, B.Head.ins(a, f, n0, c0), eq, code.is(f, n0, B.Head.ins(a, f, n0, c0), ws2, fs, found, l2))))))}},
    tested(m2, r2, Fa.Eng(far, g2), us, n0, a, f, c0, ws2, fs, ask.fits(y, max, q, us, ks, w, x, far, m2, r2, g2, Nil{{}}, cs, Lc.take(Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), zs), st, ps, fine, side2, 1n+a, small), room2))

'''
h2=hd.replace('def goes.pass(','def full.stop('); h2=h2[:h2.index(', +rd: Ready(')].replace(', +cs: Spots(), +ws2: Words()','')
new+=h2+f''', +eq: {{Leg.run(1n+p, Lq.Code.all(n0), {LS}, {S0}, fs) == Leg.done(Nt.Status.memory(), {S2}) : Nt.Res}}) -> Co.Stopped(fs, 2n+p, B.Head.ins(a, f, n0, c0), ws, {S0}, {S2}):
  (1n+p, ({COL}, ({LS}, (Lq.Code.all(n0), (Co.asks(1n+p, {LIM}, {COL}, {ES}, c0, ws, {S0}, fs, P.Stop{{1n+p, {COL}, {LS}, {S0}}}, {LS}, {test}, {words}, (Lq.Code.all(n0), ({code}, (True{{}}, {{==}})))), ({code}, Co.ends(1n+p, Lq.Code.all(n0), {LS}, {S0}, fs, Nt.Status.memory(), {S2}, eq)))))))

'''
s=s[:k]+new+s[k:]
args=lambda n:re.findall(r'[(,] \+?(\w+):',n.replace('(+','( +'))
A='y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, vs, m2, r2, g2'
one('fc, yes, fits, rd, eq))(+h => k => goes.pass(','fc, yes, fits, rd, eq))(goes.came('+A+', cs, ws2, fc, yes, fits, rd, eq))(+h => k => goes.pass(')
one('Leg.done(Nt.Status.memory(), Lm.St(m2, r2, Fa.Eng(far, g2), us)), eq))\n    case +e0','Leg.done(Nt.Status.memory(), Lm.St(m2, r2, Fa.Eng(far, g2), us)), eq))(full.stop('+A+', fc, yes, fits, eq))\n    case +e0')
one('case Lc.End.full{+m2, +r2, +g2} _ Inl{+eq}:','case Lc.End.full{+m2, +r2, +g2} _ Inl{+eq}:')
one('(has.run(m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, room, n))(+h','(has.run(m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, room, n))((Inl{({==}, ({==}, {==}))}, tested(m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, room)))(+h')
one('side)))({==})(+h => k => k)','side)))({==})((Inl{({==}, ({==}, {==}))}, Inl{{==}}))(+h => k => k)')
open(p,'w').write(s)
