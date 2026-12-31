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
M['DM']='+i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +ws2: Words()'
M['AM']='i, m2, r2, g2, new2, old2, p, ws2'
M['O2']='He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), $DP, $WB)'
M['DP']='Bl.Len(Bl.Call.below(c))'
M['WB']='Bl.Call.under(c, m2, N.Call.word(c, ws2))'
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
M['H2']='Ss.Here{m2, r2, g2, new2, old2}'
M['NR']='Ng.run(p, c0, ws2, $S2, $GS)'
M['RR']='Leg.run(p, c0, ws2, $S2, $GS)'
M['BODY']='D.Fun.body(Sl.Fun.of(m0, f, n0, c0))'
M['CAME']='En.Came($GS, us, far, n, f, C, c0, ws, $H, p, ws2, $H2)'
M['WAY']='+c0: Nt.Ins, +cm: $CAME, +code2: {Nt.Fun.code(Nt.Fun.find($GS, f), List.length(&2, Nt.Wd, ws2)) == Some{C} : Maybe<&2, Nt.Ins>}'
M['WA']='c0, cm, code2'
M['QU']='Bl.Ends.last($X, $P, $H, n, o, ws, z)'
M['EZ']='+ez: {z == Leg.Last($RR, $GS) : Nt.Res}'
M['HITS']='(@+h: P.Stop -> Leg.Hits($RR, $GS, h) -> P.Passes(n, C, ws, $S0, $GS, h))'
M['BEG']='+f: Nt.Fn, +C: Nt.Ins, +names0: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code0: {Nt.Fun.code(Nt.Fun.find($GS, f), List.length(&2, Nt.Wd, ws)) == Some{C} : Maybe<&2, Nt.Ins>}'
M['BA']='f, C, names0, code0'
M['MEET']='@+p: Nat -> @+i: Nat -> @+m2: Words() -> @+r2: Gc.Regs -> @+g2: Hp.Eng -> @+new2: Spots() -> @+old2: Spots() -> @+ws2: Words() -> En.Ready($A0, Ss.Call.trees(c), m0, n, p, i, Ss.Here{m2, r2, g2, new2, old2}, ws2, ws) -> {z == Leg.Last(Leg.run(p, c0, ws2, $S2, $GS), $GS) : Nt.Res} -> En.Came($GS, us, far, n, f, $BODY, c0, ws, $H, p, ws2, $H2) -> (@+h: P.Stop -> Leg.Hits(Leg.run(p, c0, ws2, $S2, $GS), $GS, h) -> P.Passes(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, $S0, $GS, h)) -> $LAW'
M['FINE']='+fine: Nm.Fix.fine($X), +lanes: Bl.Fix.lanes($X)'
M['OK']='+side: He.Side($A0), +wf: Bl.Where.fine($P, zs), +holds: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws), +gc: Ss.T(Ss.Call.is_good(c))'
M['BLK']='Ss.Call.block{f, w0, vs, fs}'
M['DB']='$D, +n: Nat, +o: Ss.Go, +ws: Words(), $FINE, +side: He.Side($A0), +wf: Bl.Where.fine($P, zs), +hy: Lw.High(y, 8n), +z: Nt.Res, +ez: {z == Ss.Go.run(n, o, ws, $S0, $GS) : Nt.Res}, +f: Nt.Fn, +w0: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +holds: Lo.Holds.all(Re.Block.trees(w0, f, vs, fs), m, new, old, ks, ws), +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, $BLK)), +wsu: Ss.T(Ss.Way.suits(w0, vs)), +gc: Ss.T(Ss.Call.is_good($BLK)), +gv: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs))'
M['AB']='$A, n, o, ws, fine, lanes, side, wf, hy, z, ez, f, w0, vs, fs, holds, names, suits, wsu, gc, gv, gf'
M['LB']='Law($A, $BLK, n, o, ws, z)'
M['LEN']='Fl.Val.length(vs)'
# a def for one kind of call names its call where the frames that wait are counted
FG='frames.start(y, q, ks, Lg.Most(g2), r2, m2, us, [Gc.Spot{w, 960n}], He.Pages(far, g2), %s, fs, %s)'
TERM='Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})'
def kinds(t):
    kind={'eval.law':'Ss.Call.eval{v, fs}','apply.law':'Ss.Call.apply{t, v, u, fs}','call.law':'Ss.Call.call{t, lb, v, u, fs}','block.body':'$BLK','block.there':'$BLK'}
    def one(x,c):
        sw=lambda a:'Sg.swap('+a+', Re.Frames.are_good(fs), Sg.Frames.good($O2, fs), good, g => '+FG%('$WC','g')+')'
        x=x.replace('$GF',FG%('$WC','gf')).replace('$GE',sw(TERM)).replace('$GP',sw(TERM+' && Re.Val.is_good(u, Re.Place.value{})'))
        x=x.replace('$NR','Ng.run(p, c0, ws2, $S2, $GS)').replace('$S2','SsQ.Here.state($O2, $L2)')
        x=x.replace('$O2','He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(fs), $WC)')
        return x.replace('$WC','Bl.Call.under('+c+', m2, N.Call.word('+c+', ws2))')
    out=[]
    for d in re.split(r'(?=^def )',t,flags=re.M):
        n=re.match(r'def ([\w.]+)\(',d); c=kind.get(n[1] if n else '')
        if c:
            q=re.split(r'(    case (?:True|False)\{\}:\n)',d)
            if '{t,' in c and len(q)>1:
                d=q[0]+''.join(q[i]+one(q[i+1],c.replace('{t,','{'+q[i].split()[1][:-1]+',')) for i in range(1,len(q),2))
            else: d=one(d,c)
        out.append(d)
    return ''.join(out)
def ex(s):
    for _ in range(12):
        t=re.sub(r'\$([A-Z][A-Z0-9]*)',lambda k:M[k[1]],s)
        if t==s: return s
        s=t
    raise 1
T=open('handover/inside/lane_law.tmpl').read()
open(OUT,'w').write(ex(kinds(T)))
