# what noted.py cannot make by itself
SP='src/Targets/Spirv/Build/proofs/lane/sim_spec.bend'
force={(SP,'Is.call'),(SP,'Ends.call')}
more={'La':'src/Targets/Spirv/Build/proofs/lanes_last.bend','N':'src/Targets/Spirv/Build/proofs/lanes_now.bend','Lg':LOG}
extra={'sim_spec':'''# the frames that the run noted wait at the call c, above those that waited at the start (the marks of a lane, Compiler/Runtime/proofs/own_heap.bend)
def Made.news(o: Ow.Own, +as: List<&2, Nat>, +c: Own9.Call, +m: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  match o:
    case Ow.Own.all{}:
      Unit
    case Ow.Own.lane{_, _, _, _, _, _, _, _, +dp, _}:
      La.News(as, c, m, w, dp)

def Here.mem(h: Own9.Here) -> List<&2, Nt.Wd>:
  match h:
    case Own9.Here{m, _, _, _, _}:
      m

# r is the jump g, and says which frames were made
def Made(+own9: Ow.Own, +r: Nt.Res, +g: Nt.Res, +c: Own9.Call, +ws: List<&2, Nt.Wd>, +h: Own9.Here) -> Data:
  Hp.Ex(List<&2, Nat>, as => Gc.And({r == Lg.Logs(as, g) : Nt.Res}, Made.news(own9, as, c, Here.mem(h), N.Call.word(c, ws))))

def news.none(o: Ow.Own, +c: Own9.Call, +m: List<&2, Nt.Wd>, +w: Nt.Wd) -> Made.news(o, Nil{}, c, m, w):
  match o:
    case Ow.Own.all{}:
      Unit{}
    case Ow.Own.lane{_, _, _, _, _, _, _, _, _, _}:
      Unit{}

# no frame was made
def made.none(+own9: Ow.Own, +r: Nt.Res, +g: Nt.Res, +c: Own9.Call, +ws: List<&2, Nt.Wd>, +h: Own9.Here, e: {r == g : Nt.Res}) -> Made(own9, r, g, c, ws, h):
  (Nil{}, (e, news.none(own9, c, Here.mem(h), N.Call.word(c, ws))))
'''}
def hand(f,n,t):
    if (f,n)==('proofs_leg_run','run.cell'):
        t=t.replace('== Lg.run(n, d, Nt.Wds.snoc(ls, w), k, fs) : Nt.Res}','== Lg.Log(t, w, Lg.run(n, d, Nt.Wds.snoc(ls, w), k, fs)) : Nt.Res}')
        return t.replace('w => s2 => Lg.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)','+w => s2 => Lg.Log(t, w, Lg.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs))').replace('w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)','+w => s2 => Lg.Log(t, w, Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))')
    if (f,n)==('sim_spec','Is.call'):
        a='{r == Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)) : Nt.Res}'; assert a in t,t
        return t.replace(a,'Made(own9, r, Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)), c, ws, h)').replace(' r: Nt.Res)',' +r: Nt.Res)')
    return t
