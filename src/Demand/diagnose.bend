import Base
import ../Shared/shared.bend as Sd
import ../Compiler/Names/impl.bend as Nm
import ../Front/Term/impl.bend as T
import ../Front/Text/impl.bend as X
import ../Front/Parse/state.bend as S
import ../Front/Parse/impl.bend as P
import ../Front/Load/index.bend as I
import ../Front/Load/impl.bend as L
import ../Shared/tree.bend as Tr

# Multi-error file diagnostics
# ============================
#
# Parses every import line and every indexed top-level item (Front/Load/index.bend) of a file
# independently in a single O(bytes) pass so diagnose(path) reports ALL syntax errors in the file
# instead of stopping at the first error.

# Types
# -----

# a single parse diagnostic at byte offset `at` of `path`
type Diag is Data:
  Diag{path: X.Bytes, at: U32, why: X.Bytes}

# collected import diagnostics and resolved aliases for a file
type HeadDiag is Data:
  HeadDiag{al: List<&2, S.Alias>, diags: List<&2, Diag>}

# Imports
# -------

def Head.add_bad(ok: Bool, path: X.Bytes, at: U32, a: X.Bytes, sub: X.Bytes, al: List<&2, S.Alias>, ds: List<&2, Diag>) -> HeadDiag:
  match ok:
    case True{}:
      HeadDiag{Con{S.Alias{a, sub}, al}, ds}
    case False{}:
      HeadDiag{al, Con{Diag{path, at, X.Bytes.of("a path of plain names that ends in .bend, and a fresh alias")}, ds}}

def Head.check_one(it: L.Item, +path: X.Bytes, +top: L.Segs, +al: List<&2, S.Alias>, ds: List<&2, Diag>) -> HeadDiag:
  match it:
    case L.Item{L.Import.base{}, _}:
      HeadDiag{al, ds}
    case L.Item{L.Import.bad{}, at}:
      HeadDiag{al, Con{Diag{path, at, X.Bytes.of("an import ('import Base', or 'import <path>.bend as <Name>')")}, ds}}
    case L.Item{L.Import.file{+k, +a}, at}:
      +ks = L.Segs.start(L.Path.parts(L.Bytes.stem(k)))
      +to = L.Segs.resolve(ks, L.Path.dir(path))
      +sub = L.Segs.relative(top, to)
      +ok = Bool.and(P.Bytes.ends(k, ".bend"), Bool.and(L.Alias.fresh(al, a), Bool.and(L.Segs.is_path(ks), L.Segs.is_ok(sub, True{}))))
      Head.add_bad(ok, path, at, a, L.Path.join(sub), al, ds)

def Head.check(ims: List<&2, L.Item>, +path: X.Bytes, +top: L.Segs, hd: HeadDiag) -> HeadDiag:
  match ims hd:
    case Nil{} hd:
      hd
    case Con{it, rest} HeadDiag{al, ds}:
      Head.check(rest, path, top, Head.check_one(it, path, top, al, ds))

# Per-item parse
# --------------

type ItemDiag is Data:
  ItemDiag{w: S.World, diags: List<&2, Diag>}

def Item.out(r: S.Out<Unit>, path: X.Bytes, w: S.World, ds: List<&2, Diag>) -> ItemDiag:
  match r:
    case S.Got{s, _}:
      ItemDiag{S.State.world(s), ds}
    case S.Bad{err_at, why}:
      ItemDiag{w, Con{Diag{path, err_at, X.Bytes.of(why)}, ds}}

# parse each item independently, advancing the cursor monotonically from item to item
def Items.check(xs: List<&2, I.Item>, +path: X.Bytes, +c: X.Cur, acc: ItemDiag) -> List<&2, Diag>:
  match xs acc:
    case Nil{} ItemDiag{_, ds}:
      List.reverse(&2, Diag, ds)
    case Con{I.Item{+at, _}, rest} ItemDiag{+w, ds}:
      +c1 = X.Cur.jump(c, U32.sub(at, X.Cur.at(c)))
      Items.check(rest, path, c1, Item.out(P.P.decl()(S.State{c1, Tr.Tree.none{}, 0, Tr.Tree.none{}, w}), path, w, ds))

def File.run_head(hd: HeadDiag, xs: List<&2, I.Item>, +path: X.Bytes, +bs: X.Bytes) -> List<&2, Diag>:
  match hd:
    case HeadDiag{al, im_ds}:
      Items.check(xs, path, X.Cur.first(bs), ItemDiag{L.World.at(L.World.first, Nil{}, al), im_ds})

def File.run_fix(fix: L.Fix, +path: X.Bytes, +bs: X.Bytes, +top: L.Segs) -> List<&2, Diag>:
  match fix:
    case L.Fix{ims, xs}:
      File.run_head(Head.check(ims, path, top, HeadDiag{Nil{}, Nil{}}), xs, path, bs)

def File.with_fix(m: Maybe<&2, L.Fix>, +path: X.Bytes, +bs: X.Bytes, +top: L.Segs) -> List<&2, Diag>:
  match m:
    case Some{fix}:
      File.run_fix(fix, path, bs, top)
    case None{}:
      File.run_fix(L.Fix.of(bs), path, bs, top)

def File.run_pack(m: Maybe<&2, X.Pack>, +path: X.Bytes, fixes: Nm.Trie<L.Fix>, top: L.Segs) -> List<&2, Diag>:
  match m:
    case None{}:
      [Diag{path, 0, X.Bytes.of("a file (it does not exist)")}]
    case Some{p}:
      File.with_fix(Nm.Trie.get(L.Fix, path, fixes), path, X.Pack.bytes(p, Nil{}), top)

# report all parse errors in the file `path` of `files`
def Diagnose.file(files: L.Files, +path: X.Bytes) -> List<&2, Diag>:
  match files:
    case L.Files{first, all, fixes}:
      File.run_pack(Nm.Trie.get(X.Pack, path, all), path, fixes, List.reverse(&2, X.Bytes, L.Path.dir(first)))
