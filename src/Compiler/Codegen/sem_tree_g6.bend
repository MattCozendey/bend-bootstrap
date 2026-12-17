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
    case Cg.Cg.Ctx{sk, _, _, _, _, _, _, rc, _, _, _}:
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
