import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/decode_prog.bend as Dp
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/prog_ok.bend as Pk
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/turn.bend as Tu
import ../../Link/proofs/fronts.bend as Fr
import ../../Link/proofs/frames.bend as Fm
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/session.bend as Ss
import ../../Link/proofs/valid.bend as Va
import ../../Link/proofs/ins.bend as In
import ../../Link/proofs/laws.bend as Lw
import ../group.bend as Bg
import ./lanes_boot.bend as Lo
import ./lanes_boot_regs.bend as Lg
import ./lanes_linked.bend as Lk2
import ./lanes_boot_zero.bend as Lz
import ../../Link/proofs/buffers.bend as Bf
import ../../Model/shared/shared/tree.bend as Tr

# The run of a program for many lanes on one lane
# ===============================================
#
# ./lanes_linked.bend: the program that Program.code of ../group.bend makes of the bodies bs comes to its first turn, or has no memory for the start. ../../Link/proofs/fronts.bend: bs are
# the bodies of a source, some with an instruction in front. Here both meet: from its first turn on the machine does what the source says in Native, as for a program for one lane.

def Bodies() -> Data:
  List<&2, Cd.Body>

# the bodies bs are those of the source c, with the marks ms of the forks
def Of(+c: Rp.Source, +bs: Bodies(), +forks: Bool, +ms: Re.Marks()) -> Data:
  Fr.Fronts(Ly.Bodies.at(Lk2.Nums(bs, forks, ms), Ly.Source.here(Lk2.Nums(bs, forks, ms), c)), bs)

# The functions in memory
# -----------------------

def At(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +m: Mm.Buffers) -> Data:
  K.P2(De.Code(De.Link.words(Ly.Body.ws(Lk2.Turn()), Lk2.Nums(bs, forks, ms), Nil{}), m, Lk2.TurnAt(bs, forks)),
    Sigma<&2, &2, U32, at => K.P2(Ly.BodiesCode(bs, Lk2.Nums(bs, forks, ms), m, at), Nu.PlacesAt(bs, at, Lk2.Nums(bs, forks, ms)))>)

def at.of(t: Cd.Body, +bs: Bodies(), +nn: Re.Nums, +m: Mm.Buffers, +at: U32, h: K.P2(Ly.BodiesCode(Con{t, bs}, nn, m, at), Nu.PlacesAt(Con{t, bs}, at, nn))) ->
  K.P2(De.Code(De.Link.words(Ly.Body.ws(t), nn, Nil{}), m, at), Sigma<&2, &2, U32, a => K.P2(Ly.BodiesCode(bs, nn, m, a), Nu.PlacesAt(bs, a, nn))>):
  match t h:
    case Cd.Body{_, _, +len, _} Tuple{Tuple{x, r}, Tuple{_, p}}: (x, (U32.add(at, len), (r, p)))

def placed(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +m: Mm.Buffers, len: Ly.BodiesLen(bs), d: Nu.DistinctKeys(Lk2.All(bs, forks)), h: De.Code(Lo.Code(Lk2.Two(bs), Lk2.Linked(bs, forks)), m, 0)) -> At(bs, forks, ms, m):
  (_, (_, (_, (_, (_, l))))) = h
  +nn = Lk2.Nums(bs, forks, ms)
  at.of(Lk2.Turn(), bs, nn, m, Lk2.TurnAt(bs, forks),
    K.p2.snd(De.Code(De.Link.words(Ly.Body.ws(Lk2.Boot(Lk2.Top(bs), forks)), nn, Nil{}), m, 88), K.P2(Ly.BodiesCode(Con{Lk2.Turn(), bs}, nn, m, Lk2.TurnAt(bs, forks)), Nu.PlacesAt(Con{Lk2.Turn(), bs}, Lk2.TurnAt(bs, forks), nn)),
      Lk2.rest.of(Lk2.Boot(Lk2.Top(bs), forks), Lk2.Turn(), bs, nn, m,
        (Ly.bodies.link.at(Lk2.All(bs, forks), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, m, 5, Lk2.lens(bs, forks, len), l), Nu.places.of(Lk2.All(bs, forks), Lk2.Labels(bs, forks), ms, d)))))

# the function Turn.out is at its place
def turn.of(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +m: Mm.Buffers, h: K.P2(Ly.BodiesCode(Con{Lk2.Turn(), bs}, Lk2.Nums(bs, forks, ms), m, Lk2.TurnAt(bs, forks)), Nu.PlacesAt(Con{Lk2.Turn(), bs}, Lk2.TurnAt(bs, forks), Lk2.Nums(bs, forks, ms)))) ->
  K.P2(De.Code(De.Link.words(Ly.Body.ws(Lk2.Turn()), Lk2.Nums(bs, forks, ms), Nil{}), m, Lk2.TurnAt(bs, forks)), Re.Place.at(Lk2.Nums(bs, forks, ms), Lk.Fn.turn(), Lk2.TurnAt(bs, forks))):
  ((x, _), (p, _)) = h
  (x, p)

def turn.placed(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +m: Mm.Buffers, len: Ly.BodiesLen(bs), d: Nu.DistinctKeys(Lk2.All(bs, forks)), h: De.Code(Lo.Code(Lk2.Two(bs), Lk2.Linked(bs, forks)), m, 0)) ->
  K.P2(De.Code(De.Link.words(Ly.Body.ws(Lk2.Turn()), Lk2.Nums(bs, forks, ms), Nil{}), m, Lk2.TurnAt(bs, forks)), Re.Place.at(Lk2.Nums(bs, forks, ms), Lk.Fn.turn(), Lk2.TurnAt(bs, forks))):
  (_, (_, (_, (_, (_, l))))) = h
  +nn = Lk2.Nums(bs, forks, ms)
  turn.of(bs, forks, ms, m,
    K.p2.snd(De.Code(De.Link.words(Ly.Body.ws(Lk2.Boot(Lk2.Top(bs), forks)), nn, Nil{}), m, 88), K.P2(Ly.BodiesCode(Con{Lk2.Turn(), bs}, nn, m, Lk2.TurnAt(bs, forks)), Nu.PlacesAt(Con{Lk2.Turn(), bs}, Lk2.TurnAt(bs, forks), nn)),
      Lk2.rest.of(Lk2.Boot(Lk2.Top(bs), forks), Lk2.Turn(), bs, nn, m,
        (Ly.bodies.link.at(Lk2.All(bs, forks), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, m, 5, Lk2.lens(bs, forks, len), l), Nu.places.of(Lk2.All(bs, forks), Lk2.Labels(bs, forks), ms, d)))))

# The environment of the source
# -----------------------------

def distinct.of(b: Cd.Body, bt: Cd.Body, t: Cd.Body, +bs: Bodies(), h: Nu.DistinctKeys(Con{b, Con{bt, Con{t, bs}}})) -> Nu.DistinctKeys(bs):
  match b bt t h:
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, r}}}: r

def labels.of(b: Cd.Body, bt: Cd.Body, t: Cd.Body, +bs: Bodies(), +nn: Re.Nums, h: Nu.BodiesLabels(Con{b, Con{bt, Con{t, bs}}}, nn)) -> Nu.BodiesLabels(bs, nn):
  match b bt t h:
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, r}}}: r

def env.of(+c: Rp.Source, +ds: List<&2, Nat>, +bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +m: Mm.Buffers, +valid: {Va.Program.is_valid(Re.Marks.has_host(ms), Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool},
  +t24: {N.fits(Nms.n24(), Lk2.Top(bs)) == True{} : Bool}, +o: Of(c, bs, forks, ms), +d: Nu.DistinctKeys(Lk2.All(bs, forks)),
  lab: K.P2(Nu.LabelsOk(Lk2.Labels(bs, forks)), Nu.BodiesLabels(Lk2.All(bs, forks), Lk2.Nums(bs, forks, ms))),
  p: Sigma<&2, &2, U32, at => K.P2(Ly.BodiesCode(bs, Lk2.Nums(bs, forks, ms), m, at), Nu.PlacesAt(bs, at, Lk2.Nums(bs, forks, ms)))>) ->
  Ic.ProgEnv(c, ds, Lk2.Top(bs), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, m):
  (lok, lbs) = lab
  (+at, (hc, hp)) = p
  +nn = Lk2.Nums(bs, forks, ms)
  +hs = Ly.Source.here(nn, c)
  +ss = Ls.Source.bodies(c)
  (valid, (Pk.bodies.top.ge(bs, 8n), (t24,
    (Fr.subs.locals(hs, ss, nn, Lk2.Top(bs), Fr.source.subs(c, nn, nn), Fr.subs.locals(bs, hs, nn, Lk2.Top(bs), Fr.fronts.subs(hs, bs, nn, nn, o), Pk.bodies.top.locals(bs, 8n))),
      (lok, (Fr.subs.labels(hs, ss, nn, Fr.source.subs(c, nn, nn), Fr.subs.labels(bs, hs, nn, Fr.fronts.subs(hs, bs, nn, nn, o), labels.of(Bg.Collects.body(), Lk2.Boot(Lk2.Top(bs), forks), Lk2.Turn(), bs, nn, lbs))),
        (Fr.same.distinct(hs, ss, Fr.subs.same(hs, ss, nn, Fr.source.subs(c, nn, nn)), Fr.same.distinct(bs, hs, Fr.subs.same(bs, hs, nn, Fr.fronts.subs(hs, bs, nn, nn, o)), distinct.of(Bg.Collects.body(), Lk2.Boot(Lk2.Top(bs), forks), Lk2.Turn(), bs, d))),
          Fr.in(hs, bs, Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, m, at, o, hp, hc))))))))

# The run
# -------

def Prog(+c: Rp.Source) -> Nt.Program:
  Rp.Source.program(~Tune.layout(), c)

def Fb(+c: Rp.Source, +nf: Nat) -> Nat:
  In.FnBound(nf, Ss.Program.funs(c))

# the start of the code with the inputs i and rs
def Start(+code: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +rs: Md.Bytes()) -> Md.Cfg:
  Md.Start(code, rounds, grows, Con{i, rs})

# out of memory before the first turn; or at the first turn, after k steps with the memory m, the words of the lanes are as More of ./lanes_boot.bend says, and from there the machine does what the source says
def Runs(+c: Rp.Source, +bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +rs: Md.Bytes(), +most: U32) -> Data:
  Either<&2, &2, K.P2(Bt.BootOom.of(91n, Start(code, rounds, grows, i, rs), Nil{}, most), Lo.Is.oom(Lk2.Said(bs, forks, ms, most, grows))),
    Sigma<&2, &2, Ln.Grants(), gs => Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m => K.P2(K.P2(L.Le(k, 91n), K.P2(Bl.Same3(Sv.Spirv.first(code), m), Lo.More(Lk2.Nums(bs, forks, ms), m, Bg.Slices.pages(U32.from_nat(Lk2.Top(bs)))))),
      K.P2(Lo.Said(Lk2.Said(bs, forks, ms, most, grows), gs, most), Ss.SessionOut(Ss.TurnsBound(rs, Fb(c, nf)), nf, Prog(c), i, rs, Lz.Mem(), Lg.Regs(), Rt.Start.pages(~Tune.layout()), Sure.Steps(k, Start(code, rounds, grows, i, rs), most), gs, Nil{}, most)))>>>>

def turn.plain(+nn: Re.Nums) -> {Re.Body.here(nn, Ly.Body.ws(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n))) == Ly.Body.ws(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)) : List<&2, Cd.Word32>}:
  {==}

def turn.block(+nn: Re.Nums, +m: Mm.Buffers, +at: U32, h: De.Code(De.Link.words(Ly.Body.ws(Lk2.Turn()), nn, Nil{}), m, at)) -> Bl.Block(Tu.Out.xs(Lk.Turn.out()), nn, m, U32.add(at, 1), U32.add(U32.add(at, 1), 76)):
  Tu.turn.out.block(nn, m, at, (%Equal.sym(List<&2, Cd.Word32>, Re.Body.here(nn, Ly.Body.ws(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n))), Ly.Body.ws(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), turn.plain(nn)) : De.Code(De.Link.words(_, nn, Nil{}), m, at); h))

# a function of the program has a place
def place(+c: Rp.Source, +nn: Re.Nums, +m: Mm.Buffers, +f: Nt.Fn, +ar: Nat, +body: Nt.Ins, +e: {Nt.Fun.find(Ss.Program.funs(c), f) == Some{Nt.Fun{f, ar, body}} : Maybe<&2, Nt.Fun>}, h: Ly.BodiesIn(Ly.Source.here(nn, c), nn, m)) ->
  Sigma<&2, &2, U32, at => Re.Place.at(nn, f, at)>:
  Ss.body.in.place(f, ar, body, nn, m, Ss.body.in.of.source(c, nn, m, Nt.Fun{f, ar, body},
    K.p2.fst(Ss.FunMem(Nt.Fun{f, ar, body}, Ss.Program.funs(c)), {Nt.Fun.is_at(Nt.Fun{f, ar, body}, f) == True{} : Bool}, Ss.fun.find.mem(Ss.Program.funs(c), f, Nt.Fun{f, ar, body}, e)), h))

def env.in(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, h: Ss.ProgEnv(c, ds, top, ps, ls, ms, m)) -> Ly.BodiesIn(Ly.Source.here(Re.Nums{ps, ls, ms}, c), Re.Nums{ps, ls, ms}, m):
  (_, (_, (_, (_, (_, (_, (_, (_, x)))))))) = h
  x

# from the first turn on
def turns(+c: Rp.Source, +ds: List<&2, Nat>, +bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +most: U32, +cfg: Md.Cfg, +m: Mm.Buffers, +gs: Ln.Grants(),
  +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +t24: {N.fits(Nms.n24(), Lk2.Top(bs)) == True{} : Bool}, +hp: Re.Place.at(Lk2.Nums(bs, forks, ms), Lk.Fn.turn(), Lk2.TurnAt(bs, forks)),
  +env: Ss.ProgEnv(c, ds, Lk2.Top(bs), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, m),
  bl: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Lk2.Nums(bs, forks, ms), m, U32.add(Lk2.TurnAt(bs, forks), 1), U32.add(U32.add(Lk2.TurnAt(bs, forks), 1), 76)),
  si: Ss.StateInv(Lk2.Nums(bs, forks, ms), Lk2.Top(bs), Lk2.Two(bs), Lz.Mem(), Lg.Regs(), Rt.Start.pages(~Tune.layout()), U32.to_nat(most), Nil{}, Nil{}, True{}, m, most),
  at: Aw.At(cfg, m, U32.add(Lk2.TurnAt(bs, forks), 1), U32.from_nat(Fm.Fp(0n, Lk2.Top(bs), True{})), U32.from_nat(Fm.Alt(0n, Lk2.Top(bs), True{})), 0, Lk2.Two(bs), 4294967295, gs, Con{i, rs}, Nil{}),
  +ba: Nt.Ins, +br: Nt.Ins, +ea: {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>},
  +er: {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>},
  pa: Sigma<&2, &2, U32, a => Re.Place.at(Lk2.Nums(bs, forks, ms), Nt.Fn.rt{Rt.Rt.alloc()}, a)>, pr: Sigma<&2, &2, U32, a => Re.Place.at(Lk2.Nums(bs, forks, ms), Nt.Fn.rt{Rt.Rt.run()}, a)>) ->
  Ss.SessionOut(Ss.TurnsBound(rs, Fb(c, nf)), nf, Prog(c), i, rs, Lz.Mem(), Lg.Regs(), Rt.Start.pages(~Tune.layout()), cfg, gs, Nil{}, most):
  (+aa, +ha) = pa
  (+ar, +hr) = pr
  Ss.run.turns(rs, Fb(c, nf), nf, c, ds, Lk2.Top(bs), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, Lk2.TurnAt(bs, forks), aa, ar, ba, br, Lz.Mem(), Lg.Regs(), Rt.Start.pages(~Tune.layout()), True{}, i, cfg, m, gs, Nil{}, most,
    hm, t24, K.le.trans(5n, 8n, Lk2.Top(bs), {==}, Pk.bodies.top.ge(bs, 8n)), hp, ha, hr, ea, er, env, bl, si, at, Lw.exec.pool(rs, c, nf))

def goes(+c: Rp.Source, +ds: List<&2, Nat>, +bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +most: U32, +cfg: Md.Cfg, +m: Mm.Buffers, +gs: Ln.Grants(),
  +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +t24: {N.fits(Nms.n24(), Lk2.Top(bs)) == True{} : Bool}, +hp: Re.Place.at(Lk2.Nums(bs, forks, ms), Lk.Fn.turn(), Lk2.TurnAt(bs, forks)),
  +env: Ss.ProgEnv(c, ds, Lk2.Top(bs), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, m),
  bl: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Lk2.Nums(bs, forks, ms), m, U32.add(Lk2.TurnAt(bs, forks), 1), U32.add(U32.add(Lk2.TurnAt(bs, forks), 1), 76)),
  si: Ss.StateInv(Lk2.Nums(bs, forks, ms), Lk2.Top(bs), Lk2.Two(bs), Lz.Mem(), Lg.Regs(), Rt.Start.pages(~Tune.layout()), U32.to_nat(most), Nil{}, Nil{}, True{}, m, most),
  at: Aw.At(cfg, m, U32.add(Lk2.TurnAt(bs, forks), 1), U32.from_nat(Fm.Fp(0n, Lk2.Top(bs), True{})), U32.from_nat(Fm.Alt(0n, Lk2.Top(bs), True{})), 0, Lk2.Two(bs), 4294967295, gs, Con{i, rs}, Nil{}),
  +fa: Sigma<&2, &2, Nt.Ins, b => {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, b}} : Maybe<&2, Nt.Fun>}>,
  +fr: Sigma<&2, &2, Nt.Ins, b => {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, b}} : Maybe<&2, Nt.Fun>}>) ->
  Ss.SessionOut(Ss.TurnsBound(rs, Fb(c, nf)), nf, Prog(c), i, rs, Lz.Mem(), Lg.Regs(), Rt.Start.pages(~Tune.layout()), cfg, gs, Nil{}, most):
  (+ba, +ea) = fa
  (+br, +er) = fr
  +nn = Lk2.Nums(bs, forks, ms)
  +hin = env.in(c, ds, Lk2.Top(bs), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, m, env)
  turns(c, ds, bs, forks, ms, nf, i, rs, most, cfg, m, gs, hh, hm, t24, hp, env, bl, si, at, ba, br, ea, er, place(c, nn, m, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba, ea, hin), place(c, nn, m, Nt.Fn.rt{Rt.Rt.run()}, 2n, br, er, hin))

def Found(+c: Rp.Source, +u: Nat, +ar: Nat) -> Data:
  Sigma<&2, &2, Nt.Ins, b => {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, ar, b}} : Maybe<&2, Nt.Fun>}>

# as valid.funs of ../../Link/proofs/session.bend, for a program that may read the registers of a lane
def valid.funs(+w: Bool, c: Rp.Source, +ds: List<&2, Nat>, hv: {Va.Program.is_valid(w, Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool}) ->
  K.P2(Sigma<&2, &2, Nt.Ins, ba => {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>}>,
       Sigma<&2, &2, Nt.Ins, br => {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>}>):
  match c hv:
    case Rp.Source{+rs, +ss, +ps} hv0:
      +fs = Ss.Program.funs(Rp.Source{rs, ss, ps})
      +b2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
      +b3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
      +h123 = K.and.l(b2 && b3, Va.Fun.all_valid(w, fs, fs, ds), hv0)
      +ha = K.and.l(b2, b3, h123)
      +hr = K.and.r(b2, b3, h123)
      (Ss.fun.is_in.find.go(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}), fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, {==}, ha),
       Ss.fun.is_in.find.go(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.run()}), fs, Nt.Fn.rt{Rt.Rt.run()}, 2n, {==}, hr))

# from the start
def runs.on(+c: Rp.Source, +ds: List<&2, Nat>, +bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +rs: Md.Bytes(), +most: U32, +code: List<&2, U32>,
  +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +t24: {N.fits(Nms.n24(), Lk2.Top(bs)) == True{} : Bool}, +valid: {Va.Program.is_valid(Re.Marks.has_host(ms), Prog(c), ds) == True{} : Bool},
  +env: Ss.ProgEnv(c, ds, Lk2.Top(bs), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, Sv.Spirv.first(code)),
  bl: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Lk2.Nums(bs, forks, ms), Sv.Spirv.first(code), U32.add(Lk2.TurnAt(bs, forks), 1), U32.add(U32.add(Lk2.TurnAt(bs, forks), 1), 76)),
  h: Lk2.Starts(bs, forks, ms, U32.to_nat(most), Nil{}, code, rounds, grows, Con{i, rs}, most)) -> Runs(c, bs, forks, ms, code, nf, rounds, grows, i, rs, most):
  match h:
    case Tuple{_, Inl{oom}}: Inl{oom}
    case Tuple{Tuple{_, hp}, Inr{Tuple{+gs, Tuple{sd, Tuple{+k, Tuple{+m, Tuple{Tuple{hk, Tuple{+s3, Tuple{+s2, Tuple{+z1, Tuple{z2, Tuple{r5, Tuple{inv, hat}}}}}}}, +more}}}}}}}:
      +nn = Lk2.Nums(bs, forks, ms)
      +a = Sv.Spirv.first(code)
      +v = valid.funs(Re.Marks.has_host(ms), c, ds, valid)
      Inr{(gs, (k, (m, ((hk, (s3, more)),
        (sd, goes(c, ds, bs, forks, ms, nf, i, rs, most, Sure.Steps(k, Start(code, rounds, grows, i, rs), most), m, gs, hh, hm, t24, hp,
          Ss.env.same3(c, ds, Lk2.Top(bs), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, a, m, s3, env),
          Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), nn, a, m, U32.add(Lk2.TurnAt(bs, forks), 1), U32.add(U32.add(Lk2.TurnAt(bs, forks), 1), 76), s3, bl),
          (Lz.start(nn, Lk2.Top(bs), Lk2.Two(bs), Lg.Regs(), U32.to_nat(most), Nil{}, m, K.p2.snd({Bf.BufWords(m, 2) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}, {Bf.BufWords(m, 1) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}, s2), Lg.inv(nn, Lk2.Top(bs), Lk2.Two(bs), U32.to_nat(most), Nil{}, m, Bg.Slices.pages(U32.from_nat(Lk2.Top(bs))), inv, more)), (r5, (Ss.flat_zero.of.none(m, Mm.Buffers.at(m, 2), {==}, s2), (Ss.size_most.to.bound(m, 1, most, hm, z1), (Ss.size_most.to.bound(m, 2, most, hm, z2), ({==}, Lg.ok())))))), hat,
          K.p2.fst(Found(c, Rt.Rt.alloc(), 1n), Found(c, Rt.Rt.run(), 2n), v), K.p2.snd(Found(c, Rt.Rt.alloc(), 1n), Found(c, Rt.Rt.run(), 2n), v)))))))}

def runs.at(+c: Rp.Source, +ds: List<&2, Nat>, +bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +rs: Md.Bytes(), +most: U32, +code: List<&2, U32>,
  +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +t24: {N.fits(Nms.n24(), Lk2.Top(bs)) == True{} : Bool}, +valid: {Va.Program.is_valid(Re.Marks.has_host(ms), Prog(c), ds) == True{} : Bool}, +o: Of(c, bs, forks, ms),
  +d: Nu.DistinctKeys(Lk2.All(bs, forks)), +fit: {Lk.Labels.fit(Lk2.Labels(bs, forks)) == True{} : Bool}, p: At(bs, forks, ms, Sv.Spirv.first(code)), h: Lk2.Starts(bs, forks, ms, U32.to_nat(most), Nil{}, code, rounds, grows, Con{i, rs}, most)) ->
  Runs(c, bs, forks, ms, code, nf, rounds, grows, i, rs, most):
  (ht, hb) = p
  +m = Sv.Spirv.first(code)
  runs.on(c, ds, bs, forks, ms, nf, rounds, grows, i, rs, most, code, hh, hm, t24, valid,
    (hh, env.of(c, ds, bs, forks, ms, m, valid, t24, o, d, Nu.labels.program(Lk2.All(bs, forks), ms, Lk2.Places(bs, forks), fit), hb)), turn.block(Lk2.Nums(bs, forks, ms), m, Lk2.TurnAt(bs, forks), ht), h)

def runs.of(+c: Rp.Source, +ds: List<&2, Nat>, +bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +rs: Md.Bytes(), +most: U32, +code: List<&2, U32>,
  +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +valid: {Va.Program.is_valid(Re.Marks.has_host(ms), Prog(c), ds) == True{} : Bool}, +o: Of(c, bs, forks, ms), +len: Ly.BodiesLen(bs),
  h: Lk2.Starts(bs, forks, ms, U32.to_nat(most), Nil{}, code, rounds, grows, Con{i, rs}, most), x: Lk2.Fits(bs, forks, code)) -> Runs(c, bs, forks, ms, code, nf, rounds, grows, i, rs, most):
  ((+t24, +fits), (+e, (+d, +fit))) = x
  runs.at(c, ds, bs, forks, ms, nf, rounds, grows, i, rs, most, code, hh, hm, t24, valid, o, d, fit, placed(bs, forks, ms, Sv.Spirv.first(code), len, d, (%e : De.Code(_, Sv.Spirv.first(code), 0); Dp.first.code(code, fits))), h)

# LAW: the program that Program.code of ../group.bend makes of the bodies of a source, with or without forks, does on one lane what the source says in Native, or it has no memory for its start.
# most: the pages that the host allows
def runs(+c: Rp.Source, +ds: List<&2, Nat>, +bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +rs: Md.Bytes(), +most: U32, +code: List<&2, U32>,
  +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +valid: {Va.Program.is_valid(Re.Marks.has_host(ms), Prog(c), ds) == True{} : Bool}, +o: Of(c, bs, forks, ms),
  +e: Lk2.Coded(bs, forks, code)) -> Runs(c, bs, forks, ms, code, nf, rounds, grows, i, rs, most):
  +nn = Lk2.Nums(bs, forks, ms)
  +len = Fr.lens(Ly.Source.here(nn, c), bs, nn, o, Fr.source.full(c, nn))
  runs.of(c, ds, bs, forks, ms, nf, rounds, grows, i, rs, most, code, hh, hm, valid, o, len,
    Lk2.starts(bs, forks, ms, U32.to_nat(most), Nil{}, code, rounds, grows, Con{i, rs}, most, hh, hm, len, e), Lk2.code.is(bs, forks, code, e))
