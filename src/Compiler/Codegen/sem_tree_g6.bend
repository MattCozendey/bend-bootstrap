# compiler: tree root facts (treeG6)
# ==================================
#
# 1. tg6.ul_rc: a compiled body uses the self loop only when the def has a ref
#    cell (Cg.ref_call's is_self tests it): Bool.not(ul) || SS.LoopRefOk(True{}, ctx).
#    Proof: when the ref cell is 0, no Out of Cg.expr / Cg.tree has uses_loop.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ./impl.bend as Cg
import ./sem_spec.bend as SS

# =============================================================================
# 1. The predicate: no uses_loop
# =============================================================================

def tg6.NO(o: Cg.Cg.Out) -> Bool:
  match o:
    case Cg.Cg.Out{_, _, _, _, _, ul, _}:
      Bool.not(ul)

def tg6.NU(m: Maybe<&2, Cg.Cg.Out>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{o}:
      tg6.NO(o)

def tg6.NAO(a: Cg.Cg.ArmsOut) -> Bool:
  match a:
    case Cg.Cg.ArmsOut{_, _, _, _, _, ul, _}:
      Bool.not(ul)

def tg6.NA(m: Maybe<&2, Cg.Cg.ArmsOut>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{a}:
      tg6.NAO(a)

def tg6.EOK(r: Cg.Cg.ERes) -> Bool:
  match r:
    case Cg.Cg.ERes.one{o}:
      tg6.NU(o)
    case Cg.Cg.ERes.args{_}:
      True{}

def tg6.TOK(r: Cg.Cg.TRes) -> Bool:
  match r:
    case Cg.Cg.TRes.one{o}:
      tg6.NU(o)
    case Cg.Cg.TRes.arms{a}:
      tg6.NA(a)

# the self ref cell of the context is not 0
def tg6.Rc(ctx: Cg.Cg.Ctx) -> Bool:
  match ctx:
    case Cg.Cg.Ctx{sk, _, _, _, _, _, _, rc, _, _, _, _}:
      U32.is_ne(Mc.Img.trie.find(rc, sk), 0)

# =============================================================================
# 2. Generic lemmas
# =============================================================================

def tg6.eo(r: Cg.Cg.ERes, +h: {tg6.EOK(r) == True{} : Bool}) -> {tg6.NU(Cg.Cg.eres.out(r)) == True{} : Bool}:
  match r:
    case Cg.Cg.ERes.one{o}:
      h
    case Cg.Cg.ERes.args{_}:
      {==}

def tg6.to(r: Cg.Cg.TRes, +h: {tg6.TOK(r) == True{} : Bool}) -> {tg6.NU(Cg.Cg.tres.out(r)) == True{} : Bool}:
  match r:
    case Cg.Cg.TRes.one{o}:
      h
    case Cg.Cg.TRes.arms{_}:
      {==}

def tg6.ta(r: Cg.Cg.TRes, +h: {tg6.TOK(r) == True{} : Bool}) -> {tg6.NA(Cg.Cg.tres.arms(r)) == True{} : Bool}:
  match r:
    case Cg.Cg.TRes.arms{a}:
      h
    case Cg.Cg.TRes.one{_}:
      {==}

def tg6.nor(a: Bool, -b: Bool, +ha: {Bool.not(a) == True{} : Bool}, +hb: {Bool.not(b) == True{} : Bool}) ->
  {Bool.not(a || b) == True{} : Bool}:
  match a:
    case True{}:
      K.bool.ff({Bool.not(True{} || b) == True{} : Bool}, ha)
    case False{}:
      hb

def tg6.and_f(a: Bool, -b: Bool, +hb: {b == False{} : Bool}) -> {a && b == False{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      {==}

def tg6.bind(m: Maybe<&2, Cg.Cg.Out>, -F: Cg.Cg.Out -> Maybe<&2, Cg.Cg.Out>, +hm: {tg6.NU(m) == True{} : Bool},
  hf: @+o:Cg.Cg.Out -> @+ho:{tg6.NO(o) == True{} : Bool} -> {tg6.NU(F(o)) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.bind_out(m, F)) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+o}:
      hf(o, hm)

def tg6.bargs(m: Maybe<&2, Cg.Cg.ArgsOut>, -F: Cg.Cg.ArgsOut -> Maybe<&2, Cg.Cg.Out>,
  hf: @+a:Cg.Cg.ArgsOut -> {tg6.NU(F(a)) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.bind_args(m, F)) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+a}:
      hf(a)

def tg6.bstmt(m: Maybe<&2, Cr.Cir.Stmt>, -F: Cr.Cir.Stmt -> Maybe<&2, Cg.Cg.Out>,
  hf: @+s:Cr.Cir.Stmt -> {tg6.NU(F(s)) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.bind_stmt(m, F)) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+s}:
      hf(s)

def tg6.barms(m: Maybe<&2, Cg.Cg.ArmsOut>, -F: Cg.Cg.ArmsOut -> Maybe<&2, Cg.Cg.Out>, +hm: {tg6.NA(m) == True{} : Bool},
  hf: @+a:Cg.Cg.ArmsOut -> @+ha:{tg6.NAO(a) == True{} : Bool} -> {tg6.NU(F(a)) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.bind_arms(m, F)) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+a}:
      hf(a, hm)

def tg6.mif(c: Bool, -T: Unit -> Maybe<&2, Cg.Cg.Out>, -E: Unit -> Maybe<&2, Cg.Cg.Out>,
  +ht: {tg6.NU(T(Unit{})) == True{} : Bool}, +he: {tg6.NU(E(Unit{})) == True{} : Bool}) ->
  {tg6.NU(Mc.Img.maybe_if(Cg.Cg.Out, c, T, E)) == True{} : Bool}:
  match c:
    case True{}:
      ht
    case False{}:
      he

def tg6.tb(c: Bool, -T: Unit -> Maybe<&2, Cg.Cg.Out>, -E: Unit -> Maybe<&2, Cg.Cg.Out>,
  +ht: {tg6.NU(T(Unit{})) == True{} : Bool}, +he: {tg6.NU(E(Unit{})) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.tbr.bool(c, T, E)) == True{} : Bool}:
  match c:
    case True{}:
      ht
    case False{}:
      he

def tg6.live(c: Bool, -T: Unit -> Maybe<&2, Cg.Cg.Out>, +ht: {tg6.NU(T(Unit{})) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.ebr.live(c, T)) == True{} : Bool}:
  match c:
    case True{}:
      ht
    case False{}:
      {==}

def tg6.emaybe(-A: Data, m: Maybe<&2, A>, -S: A -> Maybe<&2, Cg.Cg.Out>, -N: Unit -> Maybe<&2, Cg.Cg.Out>,
  hs: @+x:A -> {tg6.NU(S(x)) == True{} : Bool}, +hn: {tg6.NU(N(Unit{})) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.ebr.maybe(A, m, S, N)) == True{} : Bool}:
  match m:
    case Some{+x}:
      hs(x)
    case None{}:
      hn

def tg6.tnat(m: Maybe<&2, Cg.Cg.NatMatch>, -S: Cg.Cg.NatMatch -> Maybe<&2, Cg.Cg.Out>, -N: Unit -> Maybe<&2, Cg.Cg.Out>,
  hs: @+x:Cg.Cg.NatMatch -> {tg6.NU(S(x)) == True{} : Bool}, +hn: {tg6.NU(N(Unit{})) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.tbr.nat(m, S, N)) == True{} : Bool}:
  match m:
    case Some{+x}:
      hs(x)
    case None{}:
      hn

def tg6.ismat(t: Bk.Term, -M: Unit -> Maybe<&2, Cg.Cg.Out>, -O: Unit -> Maybe<&2, Cg.Cg.Out>,
  +hm: {tg6.NU(M(Unit{})) == True{} : Bool}, +ho: {tg6.NU(O(Unit{})) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.tbr.is_mat(t, M, O)) == True{} : Bool}:
  match t:
    case Bk.Term.Mat{_, _, _}:
      hm
    case Bk.Term.Var{+zi}:
      ho
    case Bk.Term.Ref{+zk}:
      ho
    case Bk.Term.Ann{+zx, +zT}:
      ho
    case Bk.Term.Let{+zq, +zv, +zf}:
      ho
    case Bk.Term.Typ{+zq}:
      ho
    case Bk.Term.Min{+za, +zb}:
      ho
    case Bk.Term.All{+zq, +zA, +zB}:
      ho
    case Bk.Term.Lam{+zq, +zf}:
      ho
    case Bk.Term.App{+zq, +zf, +zx}:
      ho
    case Bk.Term.Sig{+zq, +zA, +zB}:
      ho
    case Bk.Term.Tup{+zq, +za, +zb}:
      ho
    case Bk.Term.Prj{+zh}:
      ho
    case Bk.Term.Enu{+zks}:
      ho
    case Bk.Term.Lab{+zk}:
      ho
    case Bk.Term.Efq{}:
      ho
    case Bk.Term.Eql{+za, +zb, +zT}:
      ho
    case Bk.Term.Rfl{}:
      ho
    case Bk.Term.Rwt{+ze, +zP, +zf}:
      ho

def tg6.mats(ms: Cg.Cg.Mats, -F: List<&2, Cg.Cg.MatArm> -> Bk.Term -> Maybe<&2, Cg.Cg.Out>,
  hf: @+arms:List<&2, Cg.Cg.MatArm> -> @+miss:Bk.Term -> {tg6.NU(F(arms, miss)) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.tbr.mats(ms, F)) == True{} : Bool}:
  match ms:
    case Cg.Cg.Mats{+arms, +miss}:
      hf(arms, miss)

def tg6.conword(mc: Maybe<&2, Bk.Term>, mwn: Maybe<&2, Bk.Term>, mwc: Maybe<&2, Bk.Term>,
  -C: Bk.Term -> Maybe<&2, Cg.Cg.Out>, -W: Bk.Term -> Bk.Term -> Maybe<&2, Cg.Cg.Out>, -N: Unit -> Maybe<&2, Cg.Cg.Out>,
  hc: @+b:Bk.Term -> {tg6.NU(C(b)) == True{} : Bool},
  hw: @+b1:Bk.Term -> @+b2:Bk.Term -> {tg6.NU(W(b1, b2)) == True{} : Bool},
  +hn: {tg6.NU(N(Unit{})) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.tbr.con_word(mc, mwn, mwc, C, W, N)) == True{} : Bool}:
  match mc:
    case Some{+bc}:
      hc(bc)
    case None{}:
      match mwn:
        case None{}:
          match mwc:
            case None{}:
              hn
            case Some{_}:
              hn
        case Some{+bnil}:
          match mwc:
            case None{}:
              hn
            case Some{t}:
              match t:
                case Bk.Term.Prj{+b2}:
                  hw(bnil, b2)
                case Bk.Term.Var{+zi}:
                  hn
                case Bk.Term.Ref{+zk}:
                  hn
                case Bk.Term.Ann{+zx, +zT}:
                  hn
                case Bk.Term.Let{+zq, +zv, +zf}:
                  hn
                case Bk.Term.Typ{+zq}:
                  hn
                case Bk.Term.Min{+za, +zb}:
                  hn
                case Bk.Term.All{+zq, +zA, +zB}:
                  hn
                case Bk.Term.Lam{+zq, +zf}:
                  hn
                case Bk.Term.App{+zq, +zf, +zx}:
                  hn
                case Bk.Term.Sig{+zq, +zA, +zB}:
                  hn
                case Bk.Term.Tup{+zq, +za, +zb}:
                  hn
                case Bk.Term.Enu{+zks}:
                  hn
                case Bk.Term.Lab{+zk}:
                  hn
                case Bk.Term.Mat{+zk, +zh, +zm}:
                  hn
                case Bk.Term.Efq{}:
                  hn
                case Bk.Term.Eql{+za, +zb, +zT}:
                  hn
                case Bk.Term.Rfl{}:
                  hn
                case Bk.Term.Rwt{+ze, +zP, +zf}:
                  hn

def tg6.natm(nm: Cg.Cg.NatMatch, -F: List<&2, Bk.Term> -> Bk.Term -> U32 -> Maybe<&2, Cg.Cg.Out>,
  hf: @+a:List<&2, Bk.Term> -> @+r:Bk.Term -> @+c:U32 -> {tg6.NU(F(a, r, c)) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.tbr.nat_match(nm, F)) == True{} : Bool}:
  match nm:
    case Cg.Cg.NatMatch{+a, +r, +c}:
      hf(a, r, c)

def tg6.envv(m: Maybe<&2, Nat>, -F: Nat -> Maybe<&2, Cg.Cg.Out>,
  hf: @+r:Nat -> {tg6.NU(F(r)) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.tbr.env_var(m, F)) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+r}:
      hf(r)

def tg6.conp(cp: Cg.Cg.ConParts, -F: Bk.Term -> Bk.Term -> Maybe<&2, Cg.Cg.Out>,
  hf: @+h:Bk.Term -> @+t:Bk.Term -> {tg6.NU(F(h, t)) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.tbr.con_parts(cp, F)) == True{} : Bool}:
  match cp:
    case Cg.Cg.ConParts{+h, +t}:
      hf(h, t)

def tg6.spine(sp: Cg.Cg.Spine, +tail: Bool,
  -R: List<&2, Word(8n)> -> List<&2, Cg.Cg.Arg> -> Maybe<&2, Cg.Cg.Out>,
  -G: Bk.Term -> List<&2, Cg.Cg.Arg> -> Maybe<&2, Cg.Cg.Out>,
  hr: @+hk:List<&2, Word(8n)> -> @+args:List<&2, Cg.Cg.Arg> -> {tg6.NU(R(hk, args)) == True{} : Bool},
  hg: @+h:Bk.Term -> @+args:List<&2, Cg.Cg.Arg> -> {tg6.NU(G(h, args)) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.ebr.spine(sp, tail, R, G)) == True{} : Bool}:
  match sp:
    case Cg.Cg.Spine{h, +args}:
      match h:
        case Bk.Term.Ref{+zk}:
          match tail:
            case True{}:
              hr(zk, args)
            case False{}:
              hr(zk, args)
        case Bk.Term.Var{+zi}:
          match tail:
            case True{}:
              hg(Bk.Term.Var{zi}, args)
            case False{}:
              {==}
        case Bk.Term.Ann{+zx, +zT}:
          match tail:
            case True{}:
              hg(Bk.Term.Ann{zx, zT}, args)
            case False{}:
              {==}
        case Bk.Term.Let{+zq, +zv, +zf}:
          match tail:
            case True{}:
              hg(Bk.Term.Let{zq, zv, zf}, args)
            case False{}:
              {==}
        case Bk.Term.Typ{+zq}:
          match tail:
            case True{}:
              hg(Bk.Term.Typ{zq}, args)
            case False{}:
              {==}
        case Bk.Term.Min{+za, +zb}:
          match tail:
            case True{}:
              hg(Bk.Term.Min{za, zb}, args)
            case False{}:
              {==}
        case Bk.Term.All{+zq, +zA, +zB}:
          match tail:
            case True{}:
              hg(Bk.Term.All{zq, zA, zB}, args)
            case False{}:
              {==}
        case Bk.Term.Lam{+zq, +zf}:
          match tail:
            case True{}:
              hg(Bk.Term.Lam{zq, zf}, args)
            case False{}:
              {==}
        case Bk.Term.App{+zq, +zf, +zx}:
          match tail:
            case True{}:
              hg(Bk.Term.App{zq, zf, zx}, args)
            case False{}:
              {==}
        case Bk.Term.Sig{+zq, +zA, +zB}:
          match tail:
            case True{}:
              hg(Bk.Term.Sig{zq, zA, zB}, args)
            case False{}:
              {==}
        case Bk.Term.Tup{+zq, +za, +zb}:
          match tail:
            case True{}:
              hg(Bk.Term.Tup{zq, za, zb}, args)
            case False{}:
              {==}
        case Bk.Term.Prj{+zh}:
          match tail:
            case True{}:
              hg(Bk.Term.Prj{zh}, args)
            case False{}:
              {==}
        case Bk.Term.Enu{+zks}:
          match tail:
            case True{}:
              hg(Bk.Term.Enu{zks}, args)
            case False{}:
              {==}
        case Bk.Term.Lab{+zk}:
          match tail:
            case True{}:
              hg(Bk.Term.Lab{zk}, args)
            case False{}:
              {==}
        case Bk.Term.Mat{+zk, +zh, +zm}:
          match tail:
            case True{}:
              hg(Bk.Term.Mat{zk, zh, zm}, args)
            case False{}:
              {==}
        case Bk.Term.Efq{}:
          match tail:
            case True{}:
              hg(Bk.Term.Efq{}, args)
            case False{}:
              {==}
        case Bk.Term.Eql{+za, +zb, +zT}:
          match tail:
            case True{}:
              hg(Bk.Term.Eql{za, zb, zT}, args)
            case False{}:
              {==}
        case Bk.Term.Rfl{}:
          match tail:
            case True{}:
              hg(Bk.Term.Rfl{}, args)
            case False{}:
              {==}
        case Bk.Term.Rwt{+ze, +zP, +zf}:
          match tail:
            case True{}:
              hg(Bk.Term.Rwt{ze, zP, zf}, args)
            case False{}:
              {==}

def tg6.scr(scruts: List<&2, Cg.Cg.Scrut>, -N: Unit -> Cg.Cg.TRes, -C: Cg.Cg.Scrut -> List<&2, Cg.Cg.Scrut> -> Cg.Cg.TRes,
  +hn: {tg6.TOK(N(Unit{})) == True{} : Bool},
  hc: @+s:Cg.Cg.Scrut -> @+rest:List<&2, Cg.Cg.Scrut> -> {tg6.TOK(C(s, rest)) == True{} : Bool}) ->
  {tg6.TOK(Cg.Cg.tbr.scruts(scruts, N, C)) == True{} : Bool}:
  match scruts:
    case Nil{}:
      hn
    case Con{+s, +rest}:
      hc(s, rest)

def tg6.mscr(scruts: List<&2, Cg.Cg.Scrut>, -N: Unit -> Cg.Cg.TRes, -U: List<&2, Cg.Cg.Scrut> -> Cg.Cg.TRes,
  -C: Nat -> List<&2, Cg.Cg.Scrut> -> Cg.Cg.TRes, -O: Unit -> Cg.Cg.TRes,
  +hn: {tg6.TOK(N(Unit{})) == True{} : Bool},
  hu: @+rest:List<&2, Cg.Cg.Scrut> -> {tg6.TOK(U(rest)) == True{} : Bool},
  hc: @+r:Nat -> @+rest:List<&2, Cg.Cg.Scrut> -> {tg6.TOK(C(r, rest)) == True{} : Bool},
  +ho: {tg6.TOK(O(Unit{})) == True{} : Bool}) ->
  {tg6.TOK(Cg.Cg.tbr.mat_scruts(scruts, N, U, C, O)) == True{} : Bool}:
  match scruts:
    case Nil{}:
      hn
    case Con{s, +rest}:
      match s:
        case Cg.Cg.Scrut.unit{}:
          hu(rest)
        case Cg.Cg.Scrut.cell{+r}:
          hc(r, rest)
        case Cg.Cg.Scrut.nat_rem{_, _}:
          ho
        case Cg.Cg.Scrut.con_tail{_}:
          ho
        case Cg.Cg.Scrut.con_pair{_, _}:
          ho
        case Cg.Cg.Scrut.word_tail{_, _}:
          ho
        case Cg.Cg.Scrut.word_val{_, _}:
          ho

# =============================================================================
# 3. The Out builders keep "no uses_loop"
# =============================================================================

def tg6.ffin(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +hnt: Bool) ->
  {tg6.NU(Cg.Cg.finish_val(tail, k, owned, dst, Cg.Cg.Out{s, mr, dp, cf, ue, False{}, hnt})) == True{} : Bool}:
  match tail:
    case True{}:
      {==}
    case False{}:
      {==}

def tg6.var(m: Maybe<&2, Nat>, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat) ->
  {tg6.NU(Cg.Cg.expr.var(m, tail, k, owned, dst, nr)) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+r}:
      match tail:
        case True{}:
          {==}
        case False{}:
          {==}

def tg6.efold(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, cell: Cr.Cir.Cell) ->
  {tg6.NU(Cg.Cg.expr_fold(tail, k, owned, dst, nr, cell)) == True{} : Bool}:
  match cell:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      match tail:
        case True{}:
          {==}
        case False{}:
          {==}

def tg6.jlet(+tail: Bool, +k: Nat, +q: Bk.Quan, +rv: Nat, +owned: List<&2, Nat>, ov: Cg.Cg.Out, ob: Cg.Cg.Out,
  +hb: {tg6.NO(ob) == True{} : Bool}) -> {tg6.NU(Cg.Cg.out.join_let(tail, k, q, rv, owned, ov, ob)) == True{} : Bool}:
  match ov:
    case Cg.Cg.Out{+vs, +vmr, +vdp, +vcf, +vue, +vul, +vhnt}:
      match ob:
        case Cg.Cg.Out{+bs, +bmr, +bdp, +bcf, +bue, +bul, +bhnt}:
          match vhnt:
            case True{}:
              {==}
            case False{}:
              hb

def tg6.jcon(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rh: Nat, +rt: Nat, +dst: Nat, oh: Cg.Cg.Out, ot: Cg.Cg.Out) ->
  {tg6.NU(Cg.Cg.out.join_con(tail, k, owned, rh, rt, dst, oh, ot)) == True{} : Bool}:
  match oh:
    case Cg.Cg.Out{+hs, +hmr, +hdp, +hcf, +hue, +hul, +hhnt}:
      match ot:
        case Cg.Cg.Out{+ts, +tmr, +tdp, +tcf, +tue, +tul, +thnt}:
          match tail:
            case True{}:
              {==}
            case False{}:
              {==}

def tg6.jsucc(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rn: Nat, +dst: Nat, on: Cg.Cg.Out) ->
  {tg6.NU(Cg.Cg.out.join_succ(tail, k, owned, rn, dst, on)) == True{} : Bool}:
  match on:
    case Cg.Cg.Out{+ns, +nmr, +ndp, +ncf, +nue, +nul, +nhnt}:
      match tail:
        case True{}:
          {==}
        case False{}:
          {==}

def tg6.jtup(tail: Bool, +k: Nat, +qv: U32, +owned: List<&2, Nat>, +ra: Nat, +rb: Nat, +dst: Nat, oa: Cg.Cg.Out, ob: Cg.Cg.Out) ->
  {tg6.NU(Cg.Cg.out.join_tup(tail, k, qv, owned, ra, rb, dst, oa, ob)) == True{} : Bool}:
  match oa:
    case Cg.Cg.Out{+as, +amr, +adp, +acf, +aue, +aul, +ahnt}:
      match ob:
        case Cg.Cg.Out{+bs, +bmr, +bdp, +bcf, +bue, +bul, +bhnt}:
          match tail:
            case True{}:
              {==}
            case False{}:
              {==}

def tg6.seqpair(+k: Nat, oh: Cg.Cg.Out, oa: Cg.Cg.Out, +ha: {tg6.NO(oa) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.out.seq_pair(k, oh, oa)) == True{} : Bool}:
  match oh:
    case Cg.Cg.Out{+hs, +hmr, +hdp, +hcf, +hue, +hul, +hhnt}:
      match oa:
        case Cg.Cg.Out{+as, +amr, +adp, +acf, +aue, +aul, +ahnt}:
          ha

def tg6.seqb(+k: Nat, oa: Cg.Cg.Out, ob: Cg.Cg.Out, +hb: {tg6.NO(ob) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.out.seq_bounded(k, oa, ob)) == True{} : Bool}:
  match oa:
    case Cg.Cg.Out{+as, +amr, +adp, +acf, +aue, +aul, +ahnt}:
      match ob:
        case Cg.Cg.Out{+bs, +bmr, +bdp, +bcf, +bue, +bul, +bhnt}:
          match ahnt:
            case True{}:
              {==}
            case False{}:
              hb

def tg6.then(+k: Nat, ao: Cg.Cg.ArgsOut, mo: Maybe<&2, Cg.Cg.Out>, +hm: {tg6.NU(mo) == True{} : Bool}) ->
  {tg6.NU(Cg.Cg.args_out.then(k, ao, mo)) == True{} : Bool}:
  match ao:
    case Cg.Cg.ArgsOut{+as, +ars, +anr, +amr, +adp, +acf, +ahnt}:
      match mo:
        case None{}:
          {==}
        case Some{o}:
          match o:
            case Cg.Cg.Out{+bs, +bmr, +bdp, +bcf, +bue, +bul, +bhnt}:
              hm

def tg6.direct(tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +rat: U32, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr: Nat, +cid: U32, +cdp: U32, +cpure: Bool, +chnt: Bool) ->
  {tg6.NU(Cg.Cg.ref_call.direct(tail, ctx, owned, rat, args, rs, dst, nr, cid, cdp, cpure, chnt)) == True{} : Bool}:
  match tail:
    case True{}:
      {==}
    case False{}:
      {==}

def tg6.fallback(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +cat: U32, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr: Nat) ->
  {tg6.NU(Cg.Cg.ref_call.fallback(tail, k, owned, rat, cat, args, rs, dst, nr)) == True{} : Bool}:
  match tail:
    case True{}:
      tg6.mif(Cg.Cg.args_all_live(args) && U32.is_ne(rat, 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(cat, 1),
        _ => Some{Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(k, owned, dst)]),
          Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
        _ => None{}, {==}, {==})
    case False{}:
      {==}

def tg6.other(can_direct: Bool, +tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +rat: U32, +cat: U32,
  +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +cid: U32, +cdp: U32, +cpure: Bool, +chnt: Bool) ->
  {tg6.NU(Cg.Cg.ref_call.other(can_direct, tail, ctx, owned, rat, cat, args, rs, dst, nr, cid, cdp, cpure, chnt)) == True{} : Bool}:
  match can_direct:
    case True{}:
      tg6.direct(tail, ctx, owned, rat, args, rs, dst, nr, cid, cdp, cpure, chnt)
    case False{}:
      tg6.fallback(tail, Cg.Cg.ctx.arity(ctx), owned, rat, cat, args, rs, dst, nr)


def tg6.prim(ctx: Cg.Cg.Ctx, is_p1: Bool, is_p2: Bool, rs: List<&2, Nat>, +tail: Bool, +owned: List<&2, Nat>,
  +hk: List<&2, Word(8n)>, +pid: U32, +nargs: Nat, +aqm: U32, +args: List<&2, Cg.Cg.Arg>, +dst: Nat, +nr: Nat) ->
  {tg6.NU(Cg.Cg.ref_call.prim(is_p1, is_p2, rs, tail, ctx, owned, hk, pid, nargs, aqm, args, dst, nr)) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+c0, +c1, +c2, +c3, +c4, +c5, +c6, +c7, +c8, +c9, +c10, +cbody}:
      match is_p1:
        case True{}:
          match is_p2:
            case True{}:
              match rs:
                case Nil{}:
                  tg6.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), 0) && Nat.is_eq(nargs, Cg.Cg.info.arity(Mc.Img.trie.find(c10, hk))) && U32.is_eq(aqm, Cg.Cg.info.qmask(Mc.Img.trie.find(c10, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), 10) && U32.is_ne(Mc.Img.trie.find(c7, hk), 0) && tail, tail, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, Mc.Img.trie.find(c7, hk), Mc.Img.trie.find(c9, hk), args, Nil{}, dst, nr, Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.pure(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(c10, hk)))
                case Con{+r0, rr0}:
                  match rr0:
                    case Nil{}:
                      tg6.bstmt(Cg.Cg.emit_prim1(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, pid, r0, dst), s => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}), +s => tg6.ffin(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}))
                    case Con{+r1, +rr}:
                      tg6.bstmt(Cg.Cg.emit_prim1(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, pid, r0, dst), s => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}), +s => tg6.ffin(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}))
            case False{}:
              match rs:
                case Nil{}:
                  tg6.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), 0) && Nat.is_eq(nargs, Cg.Cg.info.arity(Mc.Img.trie.find(c10, hk))) && U32.is_eq(aqm, Cg.Cg.info.qmask(Mc.Img.trie.find(c10, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), 10) && U32.is_ne(Mc.Img.trie.find(c7, hk), 0) && tail, tail, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, Mc.Img.trie.find(c7, hk), Mc.Img.trie.find(c9, hk), args, Nil{}, dst, nr, Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.pure(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(c10, hk)))
                case Con{+r0, rr0}:
                  match rr0:
                    case Nil{}:
                      tg6.bstmt(Cg.Cg.emit_prim1(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, pid, r0, dst), s => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}), +s => tg6.ffin(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}))
                    case Con{+r1, +rr}:
                      tg6.bstmt(Cg.Cg.emit_prim1(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, pid, r0, dst), s => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}), +s => tg6.ffin(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}))
        case False{}:
          match is_p2:
            case True{}:
              match rs:
                case Nil{}:
                  tg6.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), 0) && Nat.is_eq(nargs, Cg.Cg.info.arity(Mc.Img.trie.find(c10, hk))) && U32.is_eq(aqm, Cg.Cg.info.qmask(Mc.Img.trie.find(c10, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), 10) && U32.is_ne(Mc.Img.trie.find(c7, hk), 0) && tail, tail, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, Mc.Img.trie.find(c7, hk), Mc.Img.trie.find(c9, hk), args, Nil{}, dst, nr, Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.pure(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(c10, hk)))
                case Con{+r0, rr0}:
                  match rr0:
                    case Nil{}:
                      tg6.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), 0) && Nat.is_eq(nargs, Cg.Cg.info.arity(Mc.Img.trie.find(c10, hk))) && U32.is_eq(aqm, Cg.Cg.info.qmask(Mc.Img.trie.find(c10, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), 10) && U32.is_ne(Mc.Img.trie.find(c7, hk), 0) && tail, tail, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, Mc.Img.trie.find(c7, hk), Mc.Img.trie.find(c9, hk), args, Con{r0, Nil{}}, dst, nr, Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.pure(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(c10, hk)))
                    case Con{+r1, +rr}:
                      tg6.bstmt(Cg.Cg.emit_prim2(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, pid, r0, r1, dst), s => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}), +s => tg6.ffin(tail, Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}), owned, dst, s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}))
            case False{}:
              match rs:
                case Nil{}:
                  tg6.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), 0) && Nat.is_eq(nargs, Cg.Cg.info.arity(Mc.Img.trie.find(c10, hk))) && U32.is_eq(aqm, Cg.Cg.info.qmask(Mc.Img.trie.find(c10, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), 10) && U32.is_ne(Mc.Img.trie.find(c7, hk), 0) && tail, tail, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, Mc.Img.trie.find(c7, hk), Mc.Img.trie.find(c9, hk), args, Nil{}, dst, nr, Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.pure(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(c10, hk)))
                case Con{+r0, rr0}:
                  match rr0:
                    case Nil{}:
                      tg6.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), 0) && Nat.is_eq(nargs, Cg.Cg.info.arity(Mc.Img.trie.find(c10, hk))) && U32.is_eq(aqm, Cg.Cg.info.qmask(Mc.Img.trie.find(c10, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), 10) && U32.is_ne(Mc.Img.trie.find(c7, hk), 0) && tail, tail, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, Mc.Img.trie.find(c7, hk), Mc.Img.trie.find(c9, hk), args, Con{r0, Nil{}}, dst, nr, Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.pure(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(c10, hk)))
                    case Con{+r1, +rr}:
                      tg6.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), 0) && Nat.is_eq(nargs, Cg.Cg.info.arity(Mc.Img.trie.find(c10, hk))) && U32.is_eq(aqm, Cg.Cg.info.qmask(Mc.Img.trie.find(c10, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), 10) && U32.is_ne(Mc.Img.trie.find(c7, hk), 0) && tail, tail, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cbody}, owned, Mc.Img.trie.find(c7, hk), Mc.Img.trie.find(c9, hk), args, Con{r0, Con{r1, rr}}, dst, nr, Cg.Cg.info.id(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.depth(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.pure(Mc.Img.trie.find(c10, hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(c10, hk)))


def tg6.refcall(+tail: Bool, ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +hz: {tg6.Rc(ctx) == False{} : Bool}) ->
  {tg6.NU(Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr)) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +c1, +c2, +k, +sqmask, +c5, +c6, +rc, +c8, +c9, +c10, +cbody}:
      +ef = tg6.and_f(tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), k) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), sqmask), U32.is_ne(Mc.Img.trie.find(rc, sk), 0), hz)
      %Equal.sym(Bool, tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), k) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), sqmask) && U32.is_ne(Mc.Img.trie.find(rc, sk), 0), False{}, ef) : {tg6.NU(Cg.Cg.ref_call.self(_, tail, Cg.Cg.Ctx{sk, c1, c2, k, sqmask, c5, c6, rc, c8, c9, c10, cbody}, owned, hk, List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, rs, dst, nr)) == True{} : Bool}
      tg6.prim(Cg.Cg.Ctx{sk, c1, c2, k, sqmask, c5, c6, rc, c8, c9, c10, cbody}, U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(Cg.Cg.Ctx{sk, c1, c2, k, sqmask, c5, c6, rc, c8, c9, c10, cbody}), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(Cg.Cg.Ctx{sk, c1, c2, k, sqmask, c5, c6, rc, c8, c9, c10, cbody}), hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1), U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(Cg.Cg.Ctx{sk, c1, c2, k, sqmask, c5, c6, rc, c8, c9, c10, cbody}), hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3), rs, tail, owned, hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(Cg.Cg.Ctx{sk, c1, c2, k, sqmask, c5, c6, rc, c8, c9, c10, cbody}), hk), 255), List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, dst, nr)

def tg6.rtail(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +dst: Nat, +nr: Nat) ->
  {tg6.NU(Cg.Cg.expr.ref.tail(tail, k, owned, rat, dst, nr)) == True{} : Bool}:
  match tail:
    case True{}:
      tg6.mif(U32.is_ne(rat, 0),
        _ => Some{Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.ret_eval(k, owned, dst)]), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
        _ => None{}, {==}, {==})
    case False{}:
      {==}

def tg6.rconst(is_c: Bool, is_t: Bool, +cat: U32, +tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +rk: List<&2, Word(8n)>,
  +dst: Nat, +nr: Nat) ->
  {tg6.NU(Cg.Cg.expr.ref.const(is_c, is_t, cat, tail, ctx, owned, rk, dst, nr)) == True{} : Bool}:
  match is_c:
    case True{}:
      match is_t:
        case True{}:
          tg6.ffin(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(cat)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{})
        case False{}:
          tg6.ffin(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(cat)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{})
    case False{}:
      match is_t:
        case True{}:
          tg6.mif(U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0),
            _ => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
              Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
            _ => None{},
            tg6.ffin(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}),
            {==})
        case False{}:
          tg6.rtail(tail, Cg.Cg.ctx.arity(ctx), owned, Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), dst, nr)

def tg6.refargs(+tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +dst: Nat, ao: Cg.Cg.ArgsOut, +hz: {tg6.Rc(ctx) == False{} : Bool}) ->
  {tg6.NU(Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)) == True{} : Bool}:
  match ao:
    case Cg.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}:
      tg6.then(Cg.Cg.ctx.arity(ctx), Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
        Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2),
        tg6.refcall(tail, ctx, owned, hk, args, rs, dst, nr2, hz))

def tg6.genargs(+k: Nat, +owned: List<&2, Nat>, +rh: Nat, +args: List<&2, Cg.Cg.Arg>, +dst: Nat, ao: Cg.Cg.ArgsOut) ->
  {tg6.NU(Cg.Cg.ebr.gen_args(k, owned, rh, args, dst, ao)) == True{} : Bool}:
  match ao:
    case Cg.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}:
      tg6.mif(Cg.Cg.args_all_live(args) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n),
        _ => Cg.Cg.args_out.then(k, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
          Some{Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.g(rh)), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(k, owned, dst)]),
            Cg.Cg.nat_max(nr2, 1n+dst), 0, False{}, True{}, False{}, False{}}}),
        _ => None{}, {==}, {==})

# =============================================================================
# 4. Cg.expr: no Out has uses_loop when the self ref cell is 0
# =============================================================================

def tg6.expr(fuel: Nat, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, task: Cg.Cg.ETask,
  +hz: {tg6.Rc(ctx) == False{} : Bool}) -> {tg6.EOK(Cg.Cg.expr(fuel, ctx, env, owned, nr, task)) == True{} : Bool}:
  match fuel:
    case 0n:
      match task:
        case Cg.Cg.ETask.expr{+tail, +e, +dst}:
          {==}
        case Cg.Cg.ETask.args{+as}:
          {==}
    case 1n+f:
      match task:
        case Cg.Cg.ETask.args{as}:
          match as:
            case Nil{}:
              {==}
            case Con{a0, +rest}:
              match a0:
                case Cg.Cg.Arg{aq0, +t}:
                  match aq0:
                    case Bk.Quan.Q0{}:
                      {==}
                    case Bk.Quan.Q1{}:
                      {==}
                    case Bk.Quan.Q2{}:
                      {==}
        case Cg.Cg.ETask.expr{+tail, e, +dst}:
          match e:
            case Bk.Term.Var{+i}:
              tg6.var(Cg.Cg.env.get(env, i), tail, Cg.Cg.ctx.arity(ctx), owned, dst, nr)
            case Bk.Term.Ref{+rk}:
              tg6.rconst(U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2), U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1), Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), tail, ctx, owned, rk, dst, nr)
            case Bk.Term.Ann{+x, +xT}:
              tg6.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.expr{tail, x, dst}, hz)
            case Bk.Term.Let{+q, +v, +body}:
              tg6.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), ov => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})), ob => Cg.Cg.out.join_let(tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob))),
            tg6.bind(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), ov => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})), ob => Cg.Cg.out.join_let(tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob)), tg6.eo(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}), tg6.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}, hz)), +ov => +hov => tg6.bind(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})), ob => Cg.Cg.out.join_let(tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob), tg6.eo(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst}), tg6.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst}, hz)), +ob => +hob => tg6.jlet(tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob, hob))))
            case Bk.Term.Typ{+zq}:
              {==}
            case Bk.Term.Min{+za, +zb}:
              {==}
            case Bk.Term.All{+zq, +zA, +zB}:
              {==}
            case Bk.Term.Lam{+zq, +zf}:
              {==}
            case Bk.Term.App{+aq, +af, +ax}:
              tg6.spine(Cg.Cg.spine(Bk.Term.App{aq, af, ax}), tail, hk => +args => Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)), head => +args => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh => Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa => Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa))),
            +hk => +args => tg6.bargs(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao), +ao => tg6.refargs(tail, ctx, owned, hk, args, dst, ao, hz)),
            +head => +args => tg6.bind(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh => Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa => Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa)), tg6.eo(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr}), tg6.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr}, hz)), +oh => +hoh => tg6.bind(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa => Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa), tg6.bargs(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao), +ao => tg6.genargs(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), +oa => +hoa => tg6.seqpair(Cg.Cg.ctx.arity(ctx), oh, oa, hoa))))
            case Bk.Term.Sig{+zq, +zA, +zB}:
              {==}
            case Bk.Term.Tup{+q, +a, +b}:
              tg6.emaybe(Cr.Cir.Cell, Mc.Img.fold(Bk.Term.Tup{q, a, b}), cell => Cg.Cg.expr_fold(tail, Cg.Cg.ctx.arity(ctx), owned, dst, nr, cell), _ => Cg.Cg.ebr.maybe(U32, Cg.Cg.static_singleton(Bk.Term.Tup{q, a, b}), sc => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}), _ => Cg.Cg.ebr.maybe(Cg.Cg.ConParts, Cg.Cg.as_con(Bk.Term.Tup{q, a, b}), cp => Cg.Cg.tbr.con_parts(cp, ch => ct => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))), _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}), sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)), _ => Cg.Cg.ebr.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))))), +cell => tg6.efold(tail, Cg.Cg.ctx.arity(ctx), owned, dst, nr, cell), tg6.emaybe(U32, Cg.Cg.static_singleton(Bk.Term.Tup{q, a, b}), sc => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}), _ => Cg.Cg.ebr.maybe(Cg.Cg.ConParts, Cg.Cg.as_con(Bk.Term.Tup{q, a, b}), cp => Cg.Cg.tbr.con_parts(cp, ch => ct => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))), _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}), sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)), _ => Cg.Cg.ebr.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)))))), +sc => tg6.ffin(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}), tg6.emaybe(Cg.Cg.ConParts, Cg.Cg.as_con(Bk.Term.Tup{q, a, b}), cp => Cg.Cg.tbr.con_parts(cp, ch => ct => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))), _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}), sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)), _ => Cg.Cg.ebr.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))), +cp => tg6.conp(cp, ch => ct => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot))), +ch => +ct => tg6.bind(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)), tg6.eo(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr}), tg6.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr}, hz)), +oh => +hoh => tg6.bind(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot), tg6.eo(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr}), tg6.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr}, hz)), +ot => +hot => tg6.jcon(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))), tg6.emaybe(Bk.Term, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}), sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)), _ => Cg.Cg.ebr.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)))), +sn => tg6.bind(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on), tg6.eo(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr}), tg6.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr}, hz)), +on => +hon => tg6.jsucc(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)), tg6.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))), tg6.bind(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)), tg6.eo(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr}), tg6.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr}, hz)), +oa => +hoa => tg6.bind(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob), tg6.eo(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr}), tg6.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr}, hz)), +ob => +hob => tg6.jtup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))))))
            case Bk.Term.Prj{+zh}:
              {==}
            case Bk.Term.Enu{+zks}:
              {==}
            case Bk.Term.Lab{+lk}:
              match tail:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case Bk.Term.Mat{+zk, +zh, +zm}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{+za, +zb, +zT}:
              {==}
            case Bk.Term.Rfl{}:
              match tail:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case Bk.Term.Rwt{+ze, +zP, +zf}:
              {==}
