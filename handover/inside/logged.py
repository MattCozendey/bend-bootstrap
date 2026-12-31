# makes src/Compiler/Native/proofs/logged.bend from leg.bend: the run up to its first jump, which also notes the address of each frame that it makes. From the root: python3 handover/inside/logged.py
import re
s=open('src/Compiler/Native/proofs/leg.bend').read()
run=s[s.index('def run(n: Nat'):s.index('# The result of the whole run')]
two=s[s.index('def two.word('):s.index('# FACT: a run is the one up to its first jump')]
last=s[s.index('def last(n: Nat'):s.index('# The function that comes')]
run=run.replace('w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))\n    case +n0 Nt.Ins.store','+w => s2 => Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))))\n    case +n0 Nt.Ins.store',1).replace('case +n0 Nt.Ins.cell{t, es, d}','case +n0 Nt.Ins.cell{+t, es, d}')
assert 'Log(' in run
for f in('jump','goto','done','need'): run=re.sub(r'(?<![\w.])'+f+r'\(','Leg.'+f+'(',run)
two=two.replace('Nt.Res.need','Leg.need')
two=re.sub(r'(?<![\w.])need(\.if)?\(',lambda m:'Leg.need'+(m[1] or '')+'(',two)
last=last.replace('Nt.Ins.run(','PLAIN(')
# the runs of the functions of a call are plain ones on both sides
last=last.replace('PLAIN(p, b, ws, s, fs)','Nt.Ins.run(p, b, ws, s, fs)').replace('PLAIN(','Leg.run(')
last=re.sub(r'Nt\.Res\.need\(','Leg.need(',last)
last=last.replace('P.Fn.run(p, f, ws, s, fs)','Leg.jump(p, f, ws, s)').replace('=> Nt.Res.ret{w, s},','=> Leg.done(w, s),')
last=re.sub(r'x => Nt\.Res\.goto\(Nt\.Fun\.named\(fs, Nt\.Wd\.fn\(x\)\), List\.length\(&2, Nt\.Wd, ws\), b => [^()]*\(p, b, ws, s, fs\)\)','x => Leg.goto(p, x, ws, s)',last)
for f in('jump','goto','done','need'): last=re.sub(r'(?<![\w.])'+f+r'\(','Leg.'+f+'(',last)
i=last.index('case +n0 Nt.Ins.cell'); j=last.index('case +n0 Nt.Ins.store'); c=last[i:j]
c=c.replace('w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)','+w => s2 => Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))')
c=c.replace('+w => +s2 => last(n0, d, Nt.Wds.snoc(ls, w), s2, fs)','+w => +s2 => (%Equal.sym(Nt.Res, Strip(Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))), Strip(run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), strip.log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))) : {Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs) == _ : Nt.Res}; last(n0, d, Nt.Wds.snoc(ls, w), s2, fs))')
last=last[:i]+c+last[j:]
last=last.replace('def last(','def strip(',1).replace(' last(',' strip(').replace('=> last(','=> strip(').replace('; last(','; strip(').replace('(last(','(strip(').replace(', last(',', strip(')
W='ptr{_, _, _, _} ctor{_} odd{_} lab{_} rfl{} opq{} nil{} nat{_} word{_, _} u32{_} fun{_} exp{_} none{} hdr{_, _} fwd{_} adr{_} num{_} arr{_, _, _, _} slot{_, _} raw{_}'
W=re.findall(r'\w+\{[^}]*\}',W)
out='''# A run up to its first jump, with the frames that it makes
# =========================================================
#
# run is Leg.run of ./leg.bend, and when it ends with a jump, its result begins with the address of each frame that it made, from the first one on (Logs). FACT strip: without them it is Leg.run. So what the lemmas on blocks say of a
# run can also say where its frames are. Made by handover/inside/logged.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P
import ./leg.bend as Leg

def Adr(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case _:
      0n

def Note.at(+n: Nat, +a: Nat, +ws: P.Wds()) -> Nt.Wd:
  match n:
    case 0n:
      Nt.Wd.flat{ws, 0n}
    case 1n+(+p):
      Nt.Wd.flat{Con{Nt.Wd.adr{a}, ws}, 1n+p}

def Note.wd(w: Nt.Wd, +a: Nat) -> Nt.Wd:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      Note.at(n, a, ws)
    case w0:
      w0

# the address a before a jump
def Note(r: Nt.Res, +a: Nat) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{Note.wd(w, a), s}
    case r0:
      r0

def Log(t: Nt.Cell, +w: Nt.Wd, r: Nt.Res) -> Nt.Res:
  match t:
    case Nt.Cell.frame{}:
      Note(r, Adr(w))
    case _:
      r

def Logs(as: List<&2, Nat>, +r: Nt.Res) -> Nt.Res:
  match as:
    case Nil{}:
      r
    case Con{+a, rest}:
      Note(Logs(rest, r), a)

'''+run.rstrip()+'''

# Without the addresses
# ---------------------

def Strip.ws(ws: P.Wds()) -> P.Wds():
  match ws:
    case Con{Nt.Wd.adr{_}, rest}:
      Strip.ws(rest)
    case ws0:
      ws0

def Strip.at(+n: Nat, +ws: P.Wds()) -> P.Wds():
  match n:
    case 0n:
      ws
    case 1n+_:
      Strip.ws(ws)

def Strip.wd(w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      Nt.Wd.flat{Strip.at(n, ws), n}
    case w0:
      w0

def Strip(r: Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{Strip.wd(w), s}
    case r0:
      r0

def strip.at(n: Nat, +a: Nat, +ws: P.Wds()) -> {Strip.wd(Note.at(n, a, ws)) == Nt.Wd.flat{Strip.at(n, ws), n} : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def strip.wd(w: Nt.Wd, +a: Nat) -> {Strip.wd(Note.wd(w, a)) == Strip.wd(w) : Nt.Wd}:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      strip.at(n, a, ws)
'''+''.join(f'    case Nt.Wd.{w}:\n      {{==}}\n' for w in W)+'''
def strip.note(r: Nt.Res, +a: Nat) -> {Strip(Note(r, a)) == Strip(r) : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, +s}:
      Equal.cong(Nt.Wd, Nt.Res, v => Nt.Res.ret{v, s}, Strip.wd(Note.wd(w, a)), Strip.wd(w), strip.wd(w, a))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def strip.log(t: Nt.Cell, +w: Nt.Wd, +r: Nt.Res) -> {Strip(Log(t, w, r)) == Strip(r) : Nt.Res}:
  match t:
CELLS
def strip.logs(as: List<&2, Nat>, +r: Nt.Res) -> {Strip(Logs(as, r)) == Strip(r) : Nt.Res}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(Nt.Res, Strip(Note(Logs(rest, r), a)), Strip(Logs(rest, r)), Strip(r), strip.note(Logs(rest, r), a), strip.logs(rest, r))

def Ends(-fs: P.Fs(), a: Nt.Res, r: Nt.Res) -> Data:
  {a == Strip(r) : Nt.Res}

'''+two.rstrip()+'''

# FACT: without the addresses this is the run up to its first jump
'''+last.rstrip()+'''

# The whole run
# -------------

def Last(r: Nt.Res, +fs: P.Fs()) -> Nt.Res:
  Leg.Last(Strip(r), fs)

def last(+n: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> {Nt.Ins.run(n, c, ls, s, fs) == Last(run(n, c, ls, s, fs), fs) : Nt.Res}:
  %strip(n, c, ls, s, fs) : {Nt.Ins.run(n, c, ls, s, fs) == Leg.Last(_, fs) : Nt.Res}
  Leg.last(n, c, ls, s, fs)
'''
t=open('src/Compiler/Native/impl.bend').read(); k=t.index('type Cell is'); cs=re.findall(r'^  (Cell\.\w+)\{(.*?)\}',t[k:t.index('\n\n',k)],re.M); assert len(cs)>3
out=out.replace('CELLS',''.join(f'    case Nt.{c}{{{", ".join("_" for a in re.findall(r"\w+:", f))}}}:\n      '+('strip.note(r, Adr(w))' if c=='Cell.frame' else '{==}')+'\n' for c,f in cs))
open('src/Compiler/Native/proofs/logged.bend','w').write(out)
