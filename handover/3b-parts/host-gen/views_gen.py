import re,sys
D="SCRATCH/host/"
N=sys.argv[1]
t="".join(open(D+n,encoding="utf8").read() for n in {"views":["views_src.txt","views_src2.txt"],"fine":["fine_src.txt"],"sized":["sized_src.txt"]}[N])
if N!="fine":
    t=re.sub(r"(?<![\w.])(RR|RP|RA|RE)\(E, X",r"Fi.\1(E, X",t)
    t=re.sub(r"(?<![\w.])(change\.fine|host\.fine|env\.fine)\(",r"Fi.\1(",t)
FIELDS={"none":"{+an, _, er}","env":"{_, +g, +an, +mv, er}","open":"{_, +j, +y, +got, +no, er}","lost":"{_, +j, +no, er}",
"launch":"{+j, +c, +i, +qe, +e1, +e2, +x, +z, +w, +ib, +ys, +qs, +m1, +m2, +idle, +cur, +bound, +seen, +ran, er}",
"collect":"{_, +j, +qe, +x, +z, +ys, +qs, +g, +an, +cur, +runs, +freed, +by, er}","stop":"{_, +j, +qe, +idle, +free, er}"}
HOST={"none":"H.Host{e, ps, xs}, an","env":"H.Host{g, ps, xs}, an",
"open":"H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}",
"lost":"H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}",
"launch":"H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{z}})}, H.Answer.ok{}",
"collect":"H.Host{g, qs, S.Actors.settle(~X, xs, j, x, z, S.Answer.is_lost(an))}, an","stop":"H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}"}
TS={"$TS":"~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps($A0, Fine), ~back: F.Table.back($A0, Fine)",
"$TA2":"~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back"}
for k,v in TS.items(): t=t.replace(k,v)
def exp(m):
    head,body=m.group(1),m.group(2)
    name,par,res=head.split("|",2)
    tm,_,pa=par.rpartition(";")
    tm=tm.strip(); pa=pa.strip()
    names=[x for x in re.findall(r"(?:^|, )[~+]?(\w+): ",pa)] if pa else []
    # only top level names
    def tops(s):
        out=[];d=0;cur=""
        for ch in s:
            if ch in "({<[": d+=1
            if ch in ")}]": d-=1
            if ch==">" and not cur.endswith("-"): d-=1
            if ch=="," and d==0: out.append(cur); cur=""
            else: cur+=ch
        if cur.strip(): out.append(cur)
        return [x.strip() for x in out]
    pn=[re.match(r"[~+\-]?(\w+):",x).group(1) for x in tops(pa)]
    tn=["~"+re.match(r"~(\w+):",x).group(1) for x in tops(tm)]
    ts=(tm+", ") if tm else ""; ta=(", ".join(tn)+", ") if tn else ""
    ps=(", "+pa) if pa else ""
    out="def move.%s($P, %s+e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: @RR(E, X), m: S.Move<$A0, $OPS, e, ps, xs, q, r>%s) ->\n  %s:\n  match m:\n"%(name,ts,ps,res.replace("@!","r"))
    for l in body.strip("\n").split("\n"):
        k,b=l.strip().split(" ",1)
        out+="    case S.Move.%s%s:\n      %%Equal.sym(@RR(E, X), r, H.Response{%s}, er) : %s\n      %s\n"%(k,FIELDS[k],HOST[k],"("+res.replace("@!","_")+")" if res.startswith("@+") else res.replace("@!","_"),b)
    g=lambda s:re.sub(r"\bxs\b","S.Host.actors(E, X, h)",re.sub(r"\bps\b","S.Host.ports(E, X, h)",re.sub(r"\be\b(?!:)","S.Host.env(E, X, h)",s)))
    out+="\ndef step.%s($P, %sh: H.Host<E, X>, +q: H.Request%s) ->\n  %s:\n  match h:\n    case H.Host{+e, +ps, +xs}:\n      move.%s($A, %se, ps, xs, q, H.Host.perform($A, H.Host{e, ps, xs}, q), M.moves($A, e, ps, xs, q)%s)\n"%(
        name,ts,g(ps),g(res).replace("@!","H.Host.perform($A, h, q)"),name,ta,"".join(", "+x for x in pn))
    return out
t=re.sub(r"\$MOVE\((.*?)\)\n((?:  (?:none|env|open|lost|launch|collect|stop) [^\n]*\n)+)\$END\n",exp,t,flags=re.S)
t=t.replace("@RR(","RR(" if N=="fine" else "Fi.RR(")
open(D+N+".txt","w",encoding="utf8",newline="\n").write(t)
