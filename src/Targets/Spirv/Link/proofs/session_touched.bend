import Base
import ./state.bend as St
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../../shared/outcome.bend as Oc
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/may.bend as Hm
import ../../Machine/proofs/host/fine.bend as Fi
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./rel.bend as Re
import ./block.bend as Bl
import ./boot.bend as Bt
import ./host_step.bend as Hs
import ./decode_prog.bend as Dp
import ./turn.bend as Tu
import ./ins.bend as In
import ./session.bend as Ss
import ./laws.bend as Lw

# The words of control that a linked program touches
# ==================================================
#
# LEMMA touched: for each program that the builder links and whose run in Native is never wrong, each turn of each run touches only the words of control that Touch.may
# (../../Machine/proofs/may.bend) allows. So Touches.are_fine of ../../Machine/proofs/wait.bend holds for each dispatch, and the words behind the machine of the first lane stay
# as the host gave them.

def Statement() -> Type:
  @+c: Rp.Source -> @+ds: List<&2, Nat> -> @+w: List<&2, Word(8n)> -> Ss.CompiledProg(c, ds, w) ->
    Sigma<&2, &1, List<&2, U32>, code => {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>} & (
      @+i: List<&2, Word(8n)> -> @+rs: Md.Bytes() -> @+m: Word(Nu.n64()) -> @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> -> @+k: Nat ->
        (@+f: Nat -> @+oks: List<&2, Bool> -> {Nt.Program.run(f, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks) != Nt.End.wrong{} : Nt.End}) ->
          {Hm.Steps.may(k, Md.Start(code, rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool})>

# Steps before a step that is not bad
# -----------------------------------

def before.end(+j: Nat, +k: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, +o: Oc.Outcome, +e: {Sure.Steps(j, c, most) == Md.Cfg.end{o} : Md.Cfg}) -> {Hm.Steps.may(k, c, most) == True{} : Bool}:
  +t = Equal.trans(Md.Cfg, Sure.Steps(Nat.add(j, k), c, most), Sure.Steps(k, Sure.Steps(j, c, most), most), Md.Cfg.end{o}, Hs.steps.add(j, k, c, most),
    (%Equal.sym(Md.Cfg, Sure.Steps(j, c, most), Md.Cfg.end{o}, e) : {Sure.Steps(k, _, most) == Md.Cfg.end{o} : Md.Cfg}; Ss.steps.end(k, o, most)))
  Hm.sure.may(k, c, most, pl, Hm.sound.part(k, j, c, most, (%K.add.comm(j, k) : Hm.Sound(Sure.Steps(_, c, most));
    %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(j, k), c, most), Md.Cfg.end{o}, t) : Hm.Sound(_); {==})))

def before.on(+j: Nat, +k: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, +vs: List<&2, U32>, +mb: Mm.Buffers, +b: Nat, +r: Md.Rest, +le: L.Le(k, j), +e: {Sure.Steps(j, c, most) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}) -> {Hm.Steps.may(k, c, most) == True{} : Bool}:
  Hm.sure.may(k, c, most, pl, Hm.sound.part(k, Nat.sub(j, k), c, most, (%Equal.sym(Nat, Nat.add(k, Nat.sub(j, k)), j, K.le.sub(k, j, le)) : Hm.Sound(Sure.Steps(_, c, most));
    %Equal.sym(Md.Cfg, Sure.Steps(j, c, most), Md.Cfg.on{vs, mb, b, r}, e) : Hm.Sound(_); {==})))

# The run of a linked program
# ---------------------------

def run.may(+c: Rp.Source, +ds: List<&2, Nat>, +regs: List<&2, Nt.Wd>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +linked: List<&2, U32>,
  +eregs: {regs == Rp.Start.regs(~Tune.layout()) : List<&2, Nt.Wd>},
  +elinked: Ss.Boots(Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n), ps, ls, linked),
  +at_turn: U32, +at_alloc: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +hlim: Dp.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), +ht8: Li.Le(8n, top), +ht24: {N.fits(Nu.n24(), top) == True{} : Bool},
  +hpl_turn: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), at_turn),
  +hpl_alloc: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  +hpl_run: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_alloc: {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
  +hfind_run: {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  +henv: Ss.ProgEnv(c, ds, top, ps, ls, Nil{}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked))),
  +hbl: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  +i: List<&2, Word(8n)>, +rs: Md.Bytes(), +m: Word(Nu.n64()), +grows: List<&2, Maybe<&2, Nat>>, +rounds: List<&2, Sv.Spirv.Round>, +k: Nat,
  ne: @+f: Nat -> @+oks: List<&2, Bool> -> {Nt.Program.run(f, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks) != Nt.End.wrong{} : Nt.End}) ->
  {Hm.Steps.may(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool}:
  +prog = Rp.Source.program(~Tune.layout(), c)
  +most = Sv.Spirv.most(m)
  +fb = In.FnBound(k, Ss.Program.funs(c))
  +hmost_lt = Dp.most.lt65536(m)
  +emost = Dp.most.to_nat(m)
  +elen_regs = {(%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(~Tune.layout()), eregs) : {Nv.Wds.length(_) == 8n : Nat}; {==}) : {Nv.Wds.length(regs) == 8n : Nat}}
  +hgs_regs = {(%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(~Tune.layout()), eregs) : St.Regs(_); ({==}, Unit{})) : St.Regs(regs)}
  +hrok = {(%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(~Tune.layout()), eregs) : Bt.AllOk(_, Re.Nums{ps, ls, Nil{}}); Bt.start.regs.ok(Re.Nums{ps, ls, Nil{}})) : Bt.AllOk(regs, Re.Nums{ps, ls, Nil{}})}
  +start = Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, Con{i, rs})
  Ss.with.code.fits({Hm.Steps.may(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool}, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), hlim,
    +lim => elim => hlen0 =>
      Ss.with.boot.run({Hm.Steps.may(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool},
        regs, top, Re.Nums{ps, ls, Nil{}}, at_turn, U32.to_nat(most), Nil{}, linked, rounds, grows, Con{i, rs}, most,
        Bt.start.boot.run(regs, top, Re.Nums{ps, ls, Nil{}}, at_turn, U32.to_nat(most), Nil{}, linked, rounds, grows, Con{i, rs}, most,
          (hpl_turn, {==}), elen_regs, hrok, ht24, hmost_lt, lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen0,
          +mb => hcd => Ss.boot.code.extract.go(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n, ps, ls, linked, mb, elinked, hcd)),
        +kb => _ => eoom => before.end(kb, k, start, most, Md.shared.not(most, hmost_lt), Oc.Outcome.out_of_memory{}, eoom),
        +gs_b => +kb => +mb => _ => +s3_b => s2_b => sm1_b => sm2_b => r5_b => +hinv_b => hat_b =>
          +sb1_b = Ss.size_most.to.bound(mb, 1, most, hmost_lt, sm1_b)
          +hpg_le = Ss.boot.pages.le(regs, Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), U32.to_nat(most), mb, most, hmost_lt, hinv_b, sb1_b)
          +htop5 = Li.le([top], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{5n}, Li.E.v{0n}, (ht8, Unit{}), {==})
          Ss.with.session({Hm.Steps.may(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool},
            Ss.TurnsBound(rs, fb), k, prog, i, rs, Nil{}, regs, Rt.Start.pages(~Tune.layout()), Sure.Steps(kb, start, most), gs_b, Nil{}, most,
            Ss.run.turns(rs, fb, k, c, ds, top, ps, ls, Nil{}, at_turn, at_alloc, at_run, body_alloc, body_run,
              Nil{}, regs, Rt.Start.pages(~Tune.layout()), True{}, i, Sure.Steps(kb, start, most), mb, gs_b, Nil{}, most,
              hmost_lt, ht24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run,
              Ss.env.same3(c, ds, top, ps, ls, Nil{}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb, s3_b, henv),
              Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_b, hbl),
              (hinv_b, (r5_b, (Ss.flat_zero.of.none(mb, Mm.Buffers.at(mb, 2), {==}, s2_b), (sb1_b, (Ss.size_most.to.bound(mb, 2, most, hmost_lt, sm2_b), ({==}, hgs_regs)))))),
              hat_b, Lw.exec.pool(rs, c, k)),
            +oks => _ => ewr =>
              Empty.absurd({Hm.Steps.may(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool}, ne(k)(oks)(Equal.trans(Nt.End, Nt.Program.run(k, prog, i, rs, Ls.Pages(m), oks), Nt.Program.turns(rs, Nt.Program.turn(k, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(~Tune.layout()), U32.to_nat(most), oks}), k, prog), Nt.End.wrong{},
                (%emost : {Nt.Program.run(k, prog, i, rs, _, oks) == Nt.Program.turns(rs, Nt.Program.turn(k, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(~Tune.layout()), U32.to_nat(most), oks}), k, prog) : Nt.End}; Ss.prog.run.of.turns(c, k, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le)), ewr))),
            +oks => _ => _ => +kt => +vs => +mc => +b => +r => +ge => +eon =>
              before.on(Nat.add(kb, kt), k, start, most, Md.shared.not(most, hmost_lt), vs, mc, b, r, Ss.le.add.l(k, kb, kt, ge),
                Equal.trans(Md.Cfg, Sure.Steps(Nat.add(kb, kt), start, most), Sure.Steps(kt, Sure.Steps(kb, start, most), most), Md.Cfg.on{vs, mc, b, r}, Hs.steps.add(kb, kt, start, most), eon)),
            +oks => _ => +kt => _ => +edone =>
              +o = Ls.End.outcome(Ss.End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(k, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(~Tune.layout()), U32.to_nat(most), oks}), k, prog)))
              before.end(Nat.add(kb, kt), k, start, most, Md.shared.not(most, hmost_lt), o,
                Equal.trans(Md.Cfg, Sure.Steps(Nat.add(kb, kt), start, most), Sure.Steps(kt, Sure.Steps(kb, start, most), most), Md.Cfg.end{o}, Hs.steps.add(kb, kt, start, most), edone)))))

def touched() -> Statement():
  +c => +ds => +w => comp =>
    Ss.with.compiled(Sigma<&2, &1, List<&2, U32>, code => {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>} & (
      @+i: List<&2, Word(8n)> -> @+rs: Md.Bytes() -> @+m: Word(Nu.n64()) -> @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> -> @+k: Nat ->
        (@+f: Nat -> @+oks: List<&2, Bool> -> {Nt.Program.run(f, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks) != Nt.End.wrong{} : Nt.End}) ->
          {Hm.Steps.may(k, Md.Start(code, rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool})>, c, ds, w, comp,
      +regs => +top => +ps => +ls => +linked => +eregs => _ => +elinked => +at_turn => +at_alloc => +at_run => +body_alloc => +body_run => +ew => +hlim => +ht8 => +ht24 => +hpl_turn => +hpl_alloc => +hpl_run => +hfind_alloc => +hfind_run => +henv => +hbl =>
        (Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), (ew,
          +i => +rs => +m => +grows => +rounds => +k => ne =>
            run.may(c, ds, regs, top, ps, ls, linked, eregs, elinked, at_turn, at_alloc, at_run, body_alloc, body_run, hlim, ht8, ht24, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, henv, hbl,
              i, rs, m, grows, rounds, k, ne))))

# The module that counts and asks
# -------------------------------
#
# LEMMA waits, B1 for each program that the builder links and whose run in Native is never wrong: when a step of its run begins a dispatch on d, and the machine ends it in k turns, then
# Wait.shader ends with the same variables, and like the machine, but for the words of its question. The only premises are about the control that the host gives.

def waits.at(+c: Rp.Source, +code: List<&2, U32>, +i: List<&2, Word(8n)>, +rs: Md.Bytes(), +m: Word(Nu.n64()), +grows: List<&2, Maybe<&2, Nat>>, +rounds: List<&2, Sv.Spirv.Round>, +j: Nat, +d: Mm.Buffers, +b: Nat, +r: Md.Rest,
  +e: {Md.Steps(j, Md.Start(code, rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.On(Md.Load(d), b, r) : Md.Cfg}, +k: Nat, +vs: List<&2, U32>, +d2: Mm.Buffers, +le: L.Le(k, b), +run: {S.Shader.run(Ma.Machine.shader(), k, 0, d) == Some{Me.St{vs, d2}} : R.End()},
  h: {Hm.Steps.may(Nat.add(j, k), Md.Start(code, rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool}) -> {Wa.Touches.are_fine(Wa.Touched(k, d), Wa.Asks()) == True{} : Bool}:
  Fi.ended(k, d, vs, d2, b, r, Sv.Spirv.most(m), le, run, (%e : {Hm.Steps.may(k, _, Sv.Spirv.most(m)) == True{} : Bool}; Hm.later(j, k, Md.Start(code, rounds, grows, Con{i, rs}), Sv.Spirv.most(m), h)))

def Waits(+c: Rp.Source, +p: List<&2, Word(8n)>) -> Type:
  Sigma<&2, &1, List<&2, U32>, code => {p == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>} & (
      @+i: List<&2, Word(8n)> -> @+rs: Md.Bytes() -> @+m: Word(Nu.n64()) -> @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> ->
        (@+f: Nat -> @+oks: List<&2, Bool> -> {Nt.Program.run(f, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks) != Nt.End.wrong{} : Nt.End}) ->
        @+j: Nat -> @+d: Mm.Buffers -> @+b: Nat -> @+r: Md.Rest -> {Md.Steps(j, Md.Start(code, rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.On(Md.Load(d), b, r) : Md.Cfg} ->
        @+k: Nat -> @+vs: List<&2, U32> -> @+d2: Mm.Buffers -> L.Le(k, b) -> {S.Shader.run(Ma.Machine.shader(), k, 0, d) == Some{Me.St{vs, d2}} : R.End()} ->
        @+w: Mm.Buffers -> @+size: Nat -> @+a: Bool -> {N.fits(Nu.n30(), size) == True{} : Bool} -> {Nat.is_le(64n, size) == True{} : Bool} -> Wa.Start(w, d, size, a) ->
          Sigma<&2, &2, Mm.Buffers, w2 => K.P2({S.Shader.run(G.Wait.shader(), k, 0, w) == Some{Me.St{vs, w2}} : R.End()}, Wa.Ends(w, w2, d2, size, Wa.Touched(k, d)))>)>

def waits.of(+c: Rp.Source, +p: List<&2, Word(8n)>, h: Sigma<&2, &1, List<&2, U32>, code => {p == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>} & (
    @+i: List<&2, Word(8n)> -> @+rs: Md.Bytes() -> @+m: Word(Nu.n64()) -> @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> -> @+k: Nat ->
      (@+f: Nat -> @+oks: List<&2, Bool> -> {Nt.Program.run(f, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks) != Nt.End.wrong{} : Nt.End}) ->
        {Hm.Steps.may(k, Md.Start(code, rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool})>) -> Waits(c, p):
  match h:
    case Tuple{+code, Tuple{ep, go}}:
      (code, (ep, +i => +rs => +m => +grows => +rounds => ne => +j => +d => +b => +r => +e => +k => +vs => +d2 => +le => +run => +w => +size => +a => fits => room => start =>
        Wa.wait(k, w, d, size, a, vs, d2, fits, room, start, waits.at(c, code, i, rs, m, grows, rounds, j, d, b, r, e, k, vs, d2, le, run, go(i)(rs)(m)(grows)(rounds)(Nat.add(j, k))(ne)), run)))

def waits(+c: Rp.Source, +ds: List<&2, Nat>, +p: List<&2, Word(8n)>, comp: Ss.CompiledProg(c, ds, p)) -> Waits(c, p):
  waits.of(c, p, touched()(c)(ds)(p)(comp))
