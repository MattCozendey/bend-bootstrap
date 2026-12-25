import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as C
import ../laws.bend as L
import ../run.bend as R
import ./run_cut.bend as Cu
import ./run_read.bend as Re

# The check says yes for a book of which each def has a 1
# =======================================================

# One more command
# ----------------

def after_snoc(cs: List<&2, List<&2, Word(8n)>>, -x: List<&2, Word(8n)>, -c: C.Core) ->
  {L.Core.after(List.append(&2, List<&2, Word(8n)>, cs, [x]), c) == L.Reply.core(C.Core.run(x, L.Core.after(cs, c))) : C.Core}:
  match cs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      after_snoc(rest, x, L.Reply.core(C.Core.run(y, c)))

def book_snoc(cs: List<&2, List<&2, Word(8n)>>, -from: U32, -count: U32, -bs: List<&2, Word(8n)>) ->
  {L.Commands.book(List.append(&2, List<&2, Word(8n)>, cs, [L.Command.ask(from, count)]), bs) == L.Commands.book(cs, bs) : List<&2, Word(8n)>}:
  match cs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      book_snoc(rest, from, count, L.Command.book(y, bs))

def Reads(-ds: List<&2, Bk.Def>, -cs: List<&2, List<&2, Word(8n)>>) -> Data:
  {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>}

def reads_snoc(-ds: List<&2, Bk.Def>, +cs: List<&2, List<&2, Word(8n)>>, -from: U32, -count: U32, h: Reads(ds, cs)) ->
  Reads(ds, List.append(&2, List<&2, Word(8n)>, cs, [L.Command.ask(from, count)])):
  %Equal.sym(List<&2, Word(8n)>, L.Commands.book(List.append(&2, List<&2, Word(8n)>, cs, [L.Command.ask(from, count)]), Nil{}), L.Commands.book(cs, Nil{}), book_snoc(cs, from, count, Nil{})) :
    {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  h

def Ask(+i: Nat) -> List<&2, Word(8n)>:
  L.Command.ask(U32.from_nat(i), 1)

# the core after the commands cs, which stays a name here: a check must not run it
def Is.after(-c: C.Core, -cs: List<&2, List<&2, Word(8n)>>) -> Data:
  {c == L.Core.after(cs, C.Core.first()) : C.Core}

def after_next(+cs: List<&2, List<&2, Word(8n)>>, -x: List<&2, Word(8n)>, -c: C.Core, ec: Is.after(c, cs)) ->
  Is.after(L.Reply.core(C.Core.run(x, c)), List.append(&2, List<&2, Word(8n)>, cs, [x])):
  Equal.trans(C.Core, L.Reply.core(C.Core.run(x, c)), L.Reply.core(C.Core.run(x, L.Core.after(cs, C.Core.first()))),
    L.Core.after(List.append(&2, List<&2, Word(8n)>, cs, [x]), C.Core.first()),
    Equal.cong(C.Core, C.Core, d => L.Reply.core(C.Core.run(x, d)), c, L.Core.after(cs, C.Core.first()), ec),
    Equal.sym(C.Core, L.Core.after(List.append(&2, List<&2, Word(8n)>, cs, [x]), C.Core.first()),
      L.Reply.core(C.Core.run(x, L.Core.after(cs, C.Core.first()))), after_snoc(cs, x, C.Core.first())))

# A byte
# ------

def one_some(b: Maybe<&2, Word(8n)>, h: {Sd.Byte.is_eq(R.Byte.or(b), Sd.Byte.from_u32(49)) == True{} : Bool}) -> {b == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}:
  match b:
    case None{}:
      K.ff({None{} == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, h)
    case Some{x}:
      Equal.cong(Word(8n), Maybe<&2, Word(8n)>, y => Some{y}, x, Sd.Byte.from_u32(49), Np.word.eq(8n, x, Sd.Byte.from_u32(49), h))

def found_of(-ds: List<&2, Bk.Def>, +i: Nat, +cs: List<&2, List<&2, Word(8n)>>, -c: C.Core, ec: Is.after(c, cs), read: Reads(ds, cs),
  fits: {R.Index.fits(i) == True{} : Bool}, -bs: List<&2, Word(8n)>, eb: {bs == L.Reply.bytes(C.Core.run(Ask(i), c)) : List<&2, Word(8n)>}, one: {L.Bytes.at(bs, 12n) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}) -> L.Found<ds, i>:
  L.Found{
    cs, U32.from_nat(i), 1, 0n, read, K.eq.nat(i, U32.to_nat(U32.add(U32.from_nat(i), U32.from_nat(0n))), fits),
    (%ec : {L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), _)), 12n) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>};
     %eb : {L.Bytes.at(_, 12n) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}; one)}

# The defs, one after the other
# -----------------------------

def All(n: Nat, i: Nat, m: Nat) -> Data:
  {Nat.add(n, i) == m : Nat}

# the defs before the stop have a 1
def Stop.ok(s: R.Stop, -ds: List<&2, Bk.Def>, -m: Nat) -> Data:
  match s:
    case R.Stop{left, i, _}:
      Cu.Both<All(left, i, m), L.Founds(ds, i)>

def Said(+bs: List<&2, Word(8n)>, +i: Nat) -> Bool:
  Bool.and(Sd.Byte.is_eq(R.Byte.or(L.Bytes.at(bs, 12n)), Sd.Byte.from_u32(49)), R.Index.fits(i))

def judge_if(ok: Bool, -b: Word(8n), +bs: List<&2, Word(8n)>, -c2: C.Core, -c: C.Core, +p: Nat, +i: Nat, -ds: List<&2, Bk.Def>, -m: Nat, +cs: List<&2, List<&2, Word(8n)>>,
  +eo: {Said(bs, i) == ok : Bool}, +er: {C.Reply{bs, c2} == C.Core.run(Ask(i), c) : C.Reply}, +ec: Is.after(c, cs), +read: Reads(ds, cs), +fs: L.Founds(ds, i), all: All(1n+p, i, m),
  rec: @cs: List<&2, List<&2, Word(8n)>> -> @ec: Is.after(c2, cs) -> @read: Reads(ds, cs) -> @fs: L.Founds(ds, 1n+i) -> @all: All(p, 1n+i, m) -> Stop.ok(R.Judge.go(p, 1n+i, c2), ds, m)) ->
  Stop.ok(R.Judge.if(ok, 1n+p, i, b, c2, d => R.Judge.go(p, 1n+i, d)), ds, m):
  match ok:
    case False{}:
      Cu.Both{all, fs}
    case True{}:
      rec(
        List.append(&2, List<&2, Word(8n)>, cs, [Ask(i)]),
        (%Equal.sym(C.Core, c2, L.Reply.core(C.Core.run(Ask(i), c)), Equal.cong(C.Reply, C.Core, r => L.Reply.core(r), C.Reply{bs, c2}, C.Core.run(Ask(i), c), er)) :
            Is.after(_, List.append(&2, List<&2, Word(8n)>, cs, [Ask(i)])); after_next(cs, Ask(i), c, ec)),
        reads_snoc(ds, cs, U32.from_nat(i), 1, read),
        Tuple{
          found_of(ds, i, cs, c, ec, read, K.and.r(Sd.Byte.is_eq(R.Byte.or(L.Bytes.at(bs, 12n)), Sd.Byte.from_u32(49)), R.Index.fits(i), eo), bs,
            Equal.cong(C.Reply, List<&2, Word(8n)>, r => L.Reply.bytes(r), C.Reply{bs, c2}, C.Core.run(Ask(i), c), er),
            one_some(L.Bytes.at(bs, 12n), K.and.l(Sd.Byte.is_eq(R.Byte.or(L.Bytes.at(bs, 12n)), Sd.Byte.from_u32(49)), R.Index.fits(i), eo))),
          fs},
        (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : {_ == m : Nat}; all))

def judge_next(r: C.Reply, -c: C.Core, +p: Nat, +i: Nat, -ds: List<&2, Bk.Def>, -m: Nat, +cs: List<&2, List<&2, Word(8n)>>,
  er: {r == C.Core.run(Ask(i), c) : C.Reply}, ec: Is.after(c, cs), read: Reads(ds, cs), fs: L.Founds(ds, i), all: All(1n+p, i, m),
  rec: @c2: C.Core -> @cs: List<&2, List<&2, Word(8n)>> -> @ec: Is.after(c2, cs) -> @read: Reads(ds, cs) -> @fs: L.Founds(ds, 1n+i) -> @all: All(p, 1n+i, m) -> Stop.ok(R.Judge.go(p, 1n+i, c2), ds, m)) ->
  Stop.ok(R.Judge.next(r, 1n+p, i, d => R.Judge.go(p, 1n+i, d)), ds, m):
  match r:
    case C.Reply{+bs, c2}:
      judge_if(Said(bs, i), R.Byte.or(L.Bytes.at(bs, 12n)), bs, c2, c, p, i, ds, m, cs, {==}, er, ec, read, fs, all, rec(c2))

def judge_go(n: Nat, +i: Nat, -c: C.Core, -ds: List<&2, Bk.Def>, -m: Nat, +cs: List<&2, List<&2, Word(8n)>>, +ec: Is.after(c, cs), read: Reads(ds, cs), fs: L.Founds(ds, i), all: All(n, i, m)) ->
  Stop.ok(R.Judge.go(n, i, c), ds, m):
  match n:
    case 0n:
      Cu.Both{all, fs}
    case 1n++p:
      %Equal.sym(C.Core, c, L.Core.after(cs, C.Core.first()), ec) : Stop.ok(R.Judge.go(1n+p, i, _), ds, m)
      judge_next(C.Core.run(Ask(i), L.Core.after(cs, C.Core.first())), L.Core.after(cs, C.Core.first()), p, i, ds, m, cs, {==}, {==}, read, fs, all,
        c2 => cs2 => ec2 => read2 => fs2 => all2 => judge_go(p, 1n+i, c2, ds, m, cs2, ec2, read2, fs2, all2))

# yes: all defs have a 1
def Verdict.ok(v: R.Verdict, -ds: List<&2, Bk.Def>, m: Nat) -> Data:
  match v:
    case R.Verdict.yes{}:
      L.Founds(ds, m)
    case _:
      Unit

def judge_again(open: Bool, +left: Nat, +i: Nat, -ds: List<&2, Bk.Def>, -m: Nat, -go: Nat -> Nat -> R.Verdict, rec: @n: Nat -> @j: Nat -> @fs: L.Founds(ds, j) -> @all: All(n, j, m) -> Verdict.ok(go(n, j), ds, m),
  fs: L.Founds(ds, i), all: All(left, i, m)) -> Verdict.ok(R.Judge.again(open, left, i, go), ds, m):
  match open:
    case True{}:
      rec(left, i, fs, all)
    case False{}:
      Unit{}

def judge_stop(s: R.Stop, -ds: List<&2, Bk.Def>, -m: Nat, -go: Nat -> Nat -> R.Verdict, rec: @n: Nat -> @j: Nat -> @fs: L.Founds(ds, j) -> @all: All(n, j, m) -> Verdict.ok(go(n, j), ds, m),
  o: Stop.ok(s, ds, m)) -> Verdict.ok(R.Judge.stop(s, go), ds, m):
  match s o:
    case R.Stop{0n, i, b} Cu.Both{all, fs}:
      %all : L.Founds(ds, _)
      fs
    case R.Stop{1n+p, i, +b} Cu.Both{all, fs}:
      judge_again(Bool.or(U32.is_eq(b, 63), U32.is_eq(b, 49)), 1n+p, i, ds, m, go, rec, fs, all)

def judge_try(tries: Nat, +rows: U32, +n: Nat, +i: Nat, +ss: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, -m: Nat, +e: Cu.Each(ss, ds), fs: L.Founds(ds, i), all: All(n, i, m)) ->
  Verdict.ok(R.Judge.try(tries, rows, n, i, ss), ds, m):
  match tries:
    case 0n:
      Unit{}
    case 1n++t:
      judge_stop(R.Judge.go(n, i, L.Core.after(R.Run.commands(rows, ss), C.Core.first())), ds, m, k => j => R.Judge.try(t, U32.inc(rows), k, j, ss),
        k => j => fs2 => all2 => judge_try(t, U32.inc(rows), k, j, ss, ds, m, e, fs2, all2),
        judge_go(n, i, L.Core.after(R.Run.commands(rows, ss), C.Core.first()), ds, m, R.Run.commands(rows, ss), {==}, Re.commands_read(rows, ss, ds, e), fs, all))

def each_length(ss: List<&2, List<&2, Word(8n)>>, ds: List<&2, Bk.Def>, e: Cu.Each(ss, ds)) -> {List.length(&2, List<&2, Word(8n)>, ss) == List.length(&2, Bk.Def, ds) : Nat}:
  match ss ds e:
    case Nil{} Nil{} e:
      {==}
    case Nil{} Con{d, ds} e:
      Empty.absurd({0n == 1n+List.length(&2, Bk.Def, ds) : Nat}, e)
    case Con{s, ss} Nil{} e:
      Empty.absurd({1n+List.length(&2, List<&2, Word(8n)>, ss) == 0n : Nat}, e)
    case Con{s, ss} Con{d, ds} Cu.Both{_, e}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, List<&2, Word(8n)>, ss), List.length(&2, Bk.Def, ds), each_length(ss, ds, e))

def judge_rows(+rows: U32, +ss: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +e: Cu.Each(ss, ds)) -> Verdict.ok(R.Judge.rows(rows, ss), ds, List.length(&2, Bk.Def, ds)):
  +n = List.length(&2, List<&2, Word(8n)>, ss)
  judge_try(U32.to_nat(U32.sub(25, rows)), rows, n, 0n, ss, ds, List.length(&2, Bk.Def, ds), e, Unit{},
    Equal.trans(Nat, Nat.add(n, 0n), n, List.length(&2, Bk.Def, ds), K.add.zero(n), each_length(ss, ds, e)))

# a yes for the bytes of the defs ds is what Law.Book asks for
def judge_of(+ss: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, e: Cu.Each(ss, ds)) -> Verdict.ok(R.Judge.of(ss), ds, List.length(&2, Bk.Def, ds)):
  judge_rows(R.Rows.of(R.Bytes.all(ss, 0)), ss, ds, e)
