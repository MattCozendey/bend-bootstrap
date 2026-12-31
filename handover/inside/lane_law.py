import re
# makes src/Targets/Spirv/Build/proofs/lane_law.bend from lane_law.tmpl: run it from the root of the repo
OUT='src/Targets/Spirv/Build/proofs/lane_law.bend'
M={}
M['D']='+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts()'
M['A']='y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps'
M['A0']='y, max, q, us, ks, w, x, far, m, r, g, new, old, zs'
M['DC']='+c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words()'
M['AC']='c, n, o, ws'
M['X']='Ss.Fix{y, Gc.Lim.none{}, max, st, ps}'
M['P']='Bl.Where{q, us, ks, w, x, far}'
M['H']='Ss.Here{m, r, g, new, old}'
M['GS']='Lf.Funs(y, st, ps)'
M['BS']='Lf.Blocks(st, ps)'
M['S0']='Lm.St(m, r, Fa.Eng(far, g), us)'
M['DM']='+i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat'
M['AM']='i, m2, r2, g2, new2, old2, p'
M['O2']='He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2))'
M['L2']='Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}'
M['S2']='SsQ.Here.state($O2, $L2)'
M['SL']='Lm.St(m2, r2, Fa.Eng(far, g2), us)'
M['D3']='+m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots()'
M['A3']='m3, r3, e3, new3, old3'
M['H3']='Ss.Here{m3, r3, e3, new3, old3}'
M['K3']='Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3}'
M['S3']='SsQ.Here.state($O2, $H3)'
M['T']='Ss.Call.step($BS, c)'
M['STEPS']='Nat.add(3n, Gc.Steps(max))'
M['LAW']='Law($A, $AC, z)'
M['MID']='Mid($A, $AC, $AM)'
M['HITS']='(@+h: P.Stop -> Leg.Hits(rr, $GS, h) -> P.Passes(n, C, ws, $S0, $GS, h))'
M['BEG']='+f: Nt.Fn, +C: Nt.Ins, +names0: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code0: {Nt.Fun.code(Nt.Fun.find($GS, f), List.length(&2, Nt.Wd, ws)) == Some{C} : Maybe<&2, Nt.Ins>}'
M['BA']='f, C, names0, code0'
M['MEET']='@+p: Nat -> @+i: Nat -> @+m2: Words() -> @+r2: Gc.Regs -> @+g2: Hp.Eng -> @+new2: Spots() -> @+old2: Spots() -> @+ws2: Words() -> En.Ready($A0, Ss.Call.trees(c), m0, n, p, i, Ss.Here{m2, r2, g2, new2, old2}, ws2) -> {z == Leg.Last(Leg.run(p, c0, ws2, $S2, $GS), $GS) : Nt.Res} -> (@+h: P.Stop -> Leg.Hits(Leg.run(p, c0, ws2, $S2, $GS), $GS, h) -> P.Passes(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, $S0, $GS, h)) -> $LAW'
M['FINE']='+fine: Nm.Fix.fine($X), +lanes: Bl.Fix.lanes($X)'
M['OK']='+side: He.Side($A0), +wf: Bl.Where.fine($P, zs), +holds: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws)'
M['BLK']='Ss.Call.block{f, w0, vs, fs}'
M['DB']='$D, +n: Nat, +o: Ss.Go, +ws: Words(), $FINE, +side: He.Side($A0), +wf: Bl.Where.fine($P, zs), +hy: Lw.High(y, 8n), +z: Nt.Res, +ez: {z == Ss.Go.run(n, o, ws, $S0, $GS) : Nt.Res}, +f: Nt.Fn, +w0: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +holds: Lo.Holds.all(Re.Block.trees(w0, f, vs, fs), m, new, old, ks, ws), +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, $BLK)), +wsu: Ss.T(Ss.Way.suits(w0, vs)), +gv: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs))'
M['AB']='$A, n, o, ws, fine, lanes, side, wf, hy, z, ez, f, w0, vs, fs, holds, names, suits, wsu, gv, gf'
M['LB']='Law($A, $BLK, n, o, ws, z)'
M['LEN']='Fl.Val.length(vs)'
def ex(s):
    for _ in range(8):
        t=re.sub(r'\$([A-Z][A-Z0-9]*)',lambda k:M[k[1]],s)
        if t==s: return s
        s=t
    raise 1
T=open('handover/inside/lane_law.tmpl').read()
open(OUT,'w').write(ex(T))
