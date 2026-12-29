import Base
import ../leaf.bend as Lf
import ./list.bend as Ls

# Laws of Shared/leaf.bend
# ========================

def to_list.acc(~A: Data, t: Lf.Leaf<A>, +acc: List<&2, A>) ->
  {Lf.Leaf.to_list.go(~A, t, acc) == List.append(&2, A, Lf.Leaf.to_list(~A, t), acc) : List<&2, A>}:
  match t:
    case Lf.Leaf.one{x}:
      {==}
    case Lf.Leaf.two{+lo, +hi}:
      +lh = Lf.Leaf.to_list(~A, hi)
      +ll = Lf.Leaf.to_list(~A, lo)
      Equal.trans(List<&2, A>,
        Lf.Leaf.to_list.go(~A, lo, Lf.Leaf.to_list.go(~A, hi, acc)),
        List.append(&2, A, ll, Lf.Leaf.to_list.go(~A, hi, acc)),
        List.append(&2, A, Lf.Leaf.to_list.go(~A, lo, lh), acc),
        to_list.acc(~A, lo, Lf.Leaf.to_list.go(~A, hi, acc)),
        Equal.trans(List<&2, A>,
          List.append(&2, A, ll, Lf.Leaf.to_list.go(~A, hi, acc)),
          List.append(&2, A, ll, List.append(&2, A, lh, acc)),
          List.append(&2, A, Lf.Leaf.to_list.go(~A, lo, lh), acc),
          Equal.cong(List<&2, A>, List<&2, A>, u => List.append(&2, A, ll, u),
            Lf.Leaf.to_list.go(~A, hi, acc), List.append(&2, A, lh, acc), to_list.acc(~A, hi, acc)),
          Equal.trans(List<&2, A>,
            List.append(&2, A, ll, List.append(&2, A, lh, acc)),
            List.append(&2, A, List.append(&2, A, ll, lh), acc),
            List.append(&2, A, Lf.Leaf.to_list.go(~A, lo, lh), acc),
            Equal.sym(List<&2, A>, List.append(&2, A, List.append(&2, A, ll, lh), acc),
              List.append(&2, A, ll, List.append(&2, A, lh, acc)), Ls.app.assoc(A, ll, lh, acc)),
            Equal.cong(List<&2, A>, List<&2, A>, u => List.append(&2, A, u, acc),
              List.append(&2, A, ll, lh), Lf.Leaf.to_list.go(~A, lo, lh),
              Equal.sym(List<&2, A>, Lf.Leaf.to_list.go(~A, lo, lh), List.append(&2, A, ll, lh), to_list.acc(~A, lo, lh))))))

def to_list.two(~A: Data, +lo: Lf.Leaf<A>, +hi: Lf.Leaf<A>) ->
  {Lf.Leaf.to_list(~A, Lf.Leaf.two{lo, hi}) == List.append(&2, A, Lf.Leaf.to_list(~A, lo), Lf.Leaf.to_list(~A, hi)) : List<&2, A>}:
  to_list.acc(~A, lo, Lf.Leaf.to_list(~A, hi))
