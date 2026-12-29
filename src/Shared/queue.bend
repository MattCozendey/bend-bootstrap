import Base

# Amortized O(1) two-list deque (push front, push back, pop front)
# ================================================================
#
# Represents front ++ reverse(back). push_front and push_back are O(1);
# pop_front is O(1) amortized (reverses back into front only when front is empty).

type Queue<A: Data> is Data:
  Queue{front: List<&2, A>, back: List<&2, A>}

type Pop<A: Data> is Data:
  Pop.none{}
  Pop.some{head: A, rest: Queue<A>}

def Queue.empty(~A: Data) -> Queue<A>:
  Queue{Nil{}, Nil{}}

def Queue.push_front(~A: Data, x: A, q: Queue<A>) -> Queue<A>:
  match q:
    case Queue{f, b}:
      Queue{Con{x, f}, b}

def Queue.push_back(~A: Data, x: A, q: Queue<A>) -> Queue<A>:
  match q:
    case Queue{f, b}:
      Queue{f, Con{x, b}}

def Queue.pop_list(~A: Data, xs: List<&2, A>) -> Pop<A>:
  match xs:
    case Nil{}:
      Pop.none{}
    case Con{x, r}:
      Pop.some{x, Queue{r, Nil{}}}

def Queue.pop_front(~A: Data, q: Queue<A>) -> Pop<A>:
  match q:
    case Queue{Con{x, f}, b}:
      Pop.some{x, Queue{f, b}}
    case Queue{Nil{}, Nil{}}:
      Pop.none{}
    case Queue{Nil{}, Con{x, b}}:
      Queue.pop_list(~A, List.reverse(&2, A, Con{x, b}))
