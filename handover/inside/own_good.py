# the frames that wait at the start of a function are known by their word (Own.lane of own_heap.bend: dp, wb), so no frame of their depth is made. The copies in own/ and lane/ say it with the frames that they have:
# Frames.good and Call.good of own/frames_good.bend in place of Re.Frames.are_good and Ss.Call.is_good. own.py runs this at its end
GOOD=OUT+'frames_good.bend'
open(GOOD,'w').write('''# The frames of a call that are good for a heap
# =============================================
#
# As Frames.are_good of ../rel.bend and Call.is_good of ../sim_spec.bend. For a lane there are also the frames that waited at the start of the function: dp of them (Own.lane of ../../../Runtime/proofs/own_heap.bend). Made by handover/inside/own_good.py

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/lane_marked.bend as Mk
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../rel.bend as Re
import ../sim_spec.bend as Ss

def Fms() -> Data:
  List<&2, Fl.Frame>

def Least(o: Ow.Own, +n: Nat) -> Bool:
  match o:
    case Ow.Own.all{}:
      True{}
    case Ow.Own.lane{_, _, _, _, _, _, _, _, +dp, _}:
      Nat.is_lt(dp, n)

def Frames.good(+o: Ow.Own, +fs: Fms()) -> Bool:
  Re.Frames.are_good(fs) && Least(o, 1n+List.length(&2, Fl.Frame, fs))

# a frame that gets its value is still there
def Way.good(+o: Ow.Own, w: Fl.Way, +fs: Fms()) -> Bool:
  match w:
    case Fl.Way.frame{}:
      Re.Frames.are_good(fs) && Least(o, 2n+List.length(&2, Fl.Frame, fs))
    case _:
      Frames.good(o, fs)

def Call.good(+o: Ow.Own, c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.done{+v}:
      Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Frames.good(o, Nil{})
    case Ss.Call.block{_, +w, +vs, +fs}:
      Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Way.good(o, w, fs)
    case Ss.Call.eval{+v, +fs}:
      Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Frames.good(o, fs)
    case Ss.Call.apply{_, +f, p, +fs}:
      Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}) && Frames.good(o, fs)
    case Ss.Call.call{_, _, +f, x, +fs}:
      Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(x, Re.Place.value{}) && Frames.good(o, fs)

def least.next(o: Ow.Own, +n: Nat, h: Ss.T(Least(o, n))) -> Ss.T(Least(o, 1n+n)):
  match o h:
    case Ow.Own.all{} _:
      {==}
    case Ow.Own.lane{_, _, _, _, _, _, _, _, +dp, _} h0:
      K.le.lt(dp, 1n+n, K.le.trans(1n+dp, n, 1n+n, K.lt.le(dp, n, h0), K.le.succ(n, n, K.le.refl(n))))

# LEMMAS: a frame more, and the parts of the first one
def push(+o: Ow.Own, +vs: Fl.Val, +fs: Fms(), a: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +g: Ss.T(Frames.good(o, fs))) -> Ss.T((Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)) && Least(o, 2n+List.length(&2, Fl.Frame, fs))):
  K.and.i(Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)),
    K.and.i(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), a, K.and.l(Re.Frames.are_good(fs), Least(o, 1n+List.length(&2, Fl.Frame, fs)), g)), least.next(o, 1n+List.length(&2, Fl.Frame, fs), K.and.r(Re.Frames.are_good(fs), Least(o, 1n+List.length(&2, Fl.Frame, fs)), g)))

def vals(+o: Ow.Own, +vs: Fl.Val, +fs: Fms(), g: Ss.T((Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)) && Least(o, 2n+List.length(&2, Fl.Frame, fs)))) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  K.and.l(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), K.and.l(Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), g))

def give(+o: Ow.Own, +vs: Fl.Val, +fs: Fms(), +g: Ss.T((Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)) && Least(o, 2n+List.length(&2, Fl.Frame, fs)))) -> Ss.T(Way.good(o, Fl.Way.frame{}, fs)):
  K.and.i(Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), K.and.r(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), K.and.l(Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), g)),
    K.and.r(Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), g))

def ordinary(+o: Ow.Own, +fs: Fms(), g: Ss.T(Frames.good(o, fs))) -> Ss.T(Re.Frames.are_good(fs)):
  K.and.l(Re.Frames.are_good(fs), Least(o, 1n+List.length(&2, Fl.Frame, fs)), g)

def way.ordinary(+o: Ow.Own, w: Fl.Way, +fs: Fms(), g: Ss.T(Way.good(o, w, fs))) -> Ss.T(Re.Frames.are_good(fs)):
  match w:
    case Fl.Way.frame{}:
      K.and.l(Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), g)
    case Fl.Way.run{}:
      ordinary(o, fs, g)
    case Fl.Way.exp{}:
      ordinary(o, fs, g)
    case Fl.Way.fun{_}:
      ordinary(o, fs, g)

def swap(+a: Bool, +b: Bool, +c: Bool, +g: Ss.T(a && b), f: Ss.T(b) -> Ss.T(c)) -> Ss.T(a && c):
  K.and.i(a, c, K.and.l(a, b, g), f(K.and.r(a, b, g)))

# LEMMA: such a call is good for the ordinary heap too
def plain(+o: Ow.Own, c: Ss.Call, g: Ss.T(Call.good(o, c))) -> Ss.T(Ss.Call.is_good(c)):
  match c:
    case Ss.Call.done{+v}:
      K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Frames.good(o, Nil{}), g)
    case Ss.Call.block{_, +w, +vs, +fs}:
      swap(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Way.good(o, w, fs), Re.Frames.are_good(fs), g, h => way.ordinary(o, w, fs, h))
    case Ss.Call.eval{+v, +fs}:
      swap(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Frames.good(o, fs), Re.Frames.are_good(fs), g, h => ordinary(o, fs, h))
    case Ss.Call.apply{_, +f, +p, +fs}:
      swap(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Frames.good(o, fs), Re.Frames.are_good(fs), g, h => ordinary(o, fs, h))
    case Ss.Call.call{_, _, +f, +x, +fs}:
      swap(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(x, Re.Place.value{}), Frames.good(o, fs), Re.Frames.are_good(fs), g, h => ordinary(o, fs, h))

# how many frames a tree has
def depth(fs: Fms()) -> {Mk.Depth(Re.Frames.tree(fs)) == 1n+List.length(&2, Fl.Frame, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Mk.Depth(Re.Frames.tree(rest)), 1n+List.length(&2, Fl.Frame, rest), depth(rest))

def fresh.at(o: Ow.Own, +h: Gc.Tree, +vs: Gc.Tree, +fs: Fms(), l: Ss.T(Least(o, 1n+List.length(&2, Fl.Frame, fs)))) -> Ow.Fresh.at(o, Gc.Tree.con{h, Gc.Tree.con{Re.Frames.tree(fs), vs}}):
  match o l:
    case Ow.Own.all{} _:
      Unit{}
    case Ow.Own.lane{_, _, _, _, _, _, _, _, +dp, _} l0:
      %Equal.sym(Nat, Mk.Depth(Re.Frames.tree(fs)), 1n+List.length(&2, Fl.Frame, fs), depth(fs)) : {Nat.is_eq(dp, _) == False{} : Bool}
      K.lt.ne(dp, 1n+List.length(&2, Fl.Frame, fs), l0)

# LEMMA: a frame on the frames fs is none of those that waited
def fresh(+o: Ow.Own, +h: Gc.Tree, +vs: Gc.Tree, +fs: Fms(), g: Ss.T(Frames.good(o, fs))) -> Ow.Fresh.at(o, Gc.Tree.con{h, Gc.Tree.con{Re.Frames.tree(fs), vs}}):
  fresh.at(o, h, vs, fs, K.and.r(Re.Frames.are_good(fs), Least(o, 1n+List.length(&2, Fl.Frame, fs)), g))
''')
def argsof(t,i):
    # the arguments of the call whose ( is at i, and the end
    d=0; a=[]; s=i+1
    for j in range(i,len(t)):
        c=t[j]
        if c in '([{': d+=1
        elif c in ')]}':
            d-=1
            if d==0: a.append((s,j)); return a,j
        elif c==',' and d==1: a.append((s,j)); s=j+1
def put(t,call,n,fr):
    # one argument more behind the first n ones of each call. fr: its text, from the arguments
    i=0
    while True:
        m=re.compile(r'(?<![\w.])'+re.escape(call)+r'\(').search(t,i)
        if not m: return t
        if t[max(0,m.start()-4):m.start()]=='def ': i=m.end(); continue
        a,e=argsof(t,m.end()-1); v=fr([t[x:y].strip() for x,y in a]); k=a[n-1][1]
        t=t[:k]+', '+v+t[k:]; i=m.end()
def new(v):
    k=v[5] if v[1]=='x' else v[11]
    if k=='t': return 'fr9'
    if k=='Nt.Cell.frame{}': return 'FR9'
    return 'Unit{}'
FRP=', +fr9: Ow.Fresh(own9, t, zs)'
fix={
 ('own','sim_pt'):[('K.and.i(Re.Val.is_good(vs, Re.Place.held{}), SgQ.Frames.good(own9, fs), good, gf)','SgQ.push(own9, vs, fs, good, gf)')],
 ('lane','sim_rcall'):[('K.and.i(Re.Val.is_good(Fl.Val.con{v, Fl.Val.nil{}}, Re.Place.held{}), SgQ.Frames.good(own9, fs),','SgQ.push(own9, Fl.Val.con{v, Fl.Val.nil{}}, fs,')],
 ('lane','sim_reval'):[('K.and.i(Re.Val.is_good(Fl.Val.con{c, Fl.Val.nil{}}, Re.Place.held{}), SgQ.Frames.good(own9, fs),','SgQ.push(own9, Fl.Val.con{c, Fl.Val.nil{}}, fs,')],
 ('lane','sim_rapply'):[('K.and.i(Re.Val.is_good(Fl.Val.con{rest, Fl.Val.nil{}}, Re.Place.held{}), SgQ.Frames.good(own9, fs),','SgQ.push(own9, Fl.Val.con{rest, Fl.Val.nil{}}, fs,')],
}
fix[('lane','sim_rkit')]=[('words: Ss.T(SgQ.Call.good(own9, d))','words: Ss.T(Ss.Call.is_good(d))'),('(words(Rs9Q.call.good(own9, gs, h0, x, d, p, r, is2))','(words(SgQ.plain(own9, d, Rs9Q.call.good(own9, gs, h0, x, d, p, r, is2)))')]
GV=[('K.and.i(Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.held{}), SgQ.Frames.good(own9, rest),','K.and.i(Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.held{}), SgQ.Way.good(own9, Fl.Way.frame{}, rest),'),
 ('K.and.l(Re.Val.is_good(vs, Re.Place.held{}), SgQ.Frames.good(own9, rest), gf)','SgQ.vals(own9, vs, rest, gf)'),('K.and.r(Re.Val.is_good(vs, Re.Place.held{}), SgQ.Frames.good(own9, rest), gf)','SgQ.give(own9, vs, rest, gf)')]
DN='K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good)'
GV+=[(DN+')\n    case Con{','K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), SgQ.Frames.good(own9, Nil{}), '+DN+', gf))\n    case Con{')]
fix[('lane','sim_tail')]=GV; fix[('lane','sim_makes')]=GV
def good_file(w,n,t,d):
    t=re.sub(r'(?<![\w.])Re\.Frames\.are_good\(','SgQ.Frames.good(own9, ',t)
    t=re.sub(r'(?<![\w.])(?:Ss|Own9|Me9)\.Call\.is_good\(','SgQ.Call.good(own9, ',t)
    for a,b in fix.get((w,n),[]):
        assert a in t,(w,n,a); t=t.replace(a,b)
    t=put(t,'ShQ.cell',9,new); t=put(t,'Ow.cell',15,new)
    if (w,n)==('own','sim_heap'): t=t.replace('+holds: SsQ.Here.all(own9, h, zs, ws), +shape: Hp.Cell.shape(t, ws),\n','+holds: SsQ.Here.all(own9, h, zs, ws)'+FRP+', +shape: Hp.Cell.shape(t, ws),\n')
    if (w,n)==('own','rt_kit'): t=t.replace('all: SsQ.Here.all(own9, h, zs, ws), shape: Hp.Cell.shape(t, ws)','all: SsQ.Here.all(own9, h, zs, ws)'+FRP+', shape: Hp.Cell.shape(t, ws)')
    if (w,n)==('lane','sim_op'):
        t=t.replace('+all: SsQ.Here.all(own9, Sp.Pt.h(pt), zs, ws), +shape: Hp.Cell.shape(t, ws), +tree','+all: SsQ.Here.all(own9, Sp.Pt.h(pt), zs, ws)'+FRP+', +shape: Hp.Cell.shape(t, ws), +tree')
        t=t.replace('FR9','SgQ.fresh(own9, Gc.Tree.leaf{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Re.Val.tree(vs, True{}), Sp.Pt.fs(pt), SaQ.at.top(own9, x, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), pt, at))')
    if (w,n)==('lane','sim_take'):
        t=t.replace('+hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +v: Fl.Val','+hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +v: Fl.Val')
        t=t.replace('FR9','SgQ.fresh(own9, Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, fs, gf)')
    t=put(t,'Tk9Q.frame',16,lambda v:'gf')
    t=put(t,'RkQ.cell.last',15,lambda v:'Unit{}')
    t=put(t,'cell.op' if (w,n)==('lane','sim_op') else 'So9Q.cell.op',17,lambda v:'Unit{}')
    if (w,n)==('own','rt_norm'):
        i=t.index('Ow.up.holds('); a,e=argsof(t,t.index('(',i)); t=t[:e]+', Unit{}'+t[e:]
    assert 'FR9' not in t,(w,n)
    return t
for w,d in (('own',OUT),('lane',LANE)):
    for f in sorted(os.listdir(d)):
        if f in ('all.bend','frames_good.bend','since.bend'): continue
        t=open(d+f).read(); u=good_file(w,f[:-5],t,d)
        if u!=t: open(d+f,'w').write(reimport(u,d[:-1],{'SgQ':GOOD,'Gc':RP+'gc_spec.bend','Re':SP+'rel.bend'} if 'SgQ.' in u else {}))
a=open(OUT+'all.bend').read(); open(OUT+'all.bend','w').write(a.replace('import Base\n','import Base\nimport ./frames_good.bend as FramesGood\n'))
