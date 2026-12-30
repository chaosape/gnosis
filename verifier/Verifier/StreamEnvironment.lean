import Verifier.CopyProtocol

/-! One response at a time. The environment can choose a reply without
committing to another call, an eventual EOF or a complete session. The
file index is zero based internally. Only the ABI uses one based indices. -/
namespace Gnosis.Verifier.Stream.Copy.Environment
open Gnosis.Language

inductive InputRef where
  | stdin
  | file (index left : Nat) (fd : Int32)

def InputRef.index : InputRef -> Int32
  | .stdin => 0
  | .file i _ _ => Int32.ofNat (i+1)

def InputRef.fd : InputRef -> Int32
  | .stdin => 0
  | .file _ _ fd => fd

inductive State where
  | start (count : Nat)
  | opening (index left : Nat)
  | reading (src : InputRef)
  | writing (src : InputRef) (off : Nat) (first : UInt8) (more : Data)
  | closing (index left : Nat) (fd : Int32)
  | diagnostic (index : Int32) (next : State)
  | freeing
  | done

def files (i : Nat) : Nat -> State
  | 0 => .freeing
  | n+1 => .opening i n

def finish : InputRef -> Bool -> State
  | .stdin, _ => .freeing
  | .file i n fd, stopped => .closing i (if stopped then 0 else n) fd

def flush (src : InputRef) (off : Nat) : Data -> State
  | [] => .reading src
  | b :: bs => .writing src off b bs

inductive Effect where
  | skip
  | fault
  | read (bs : Data)
  | write (bs : Data)
  | stop (pending : Data)

structure Event where
  call : StreamCall
  effect : Effect

def Effect.apply : Effect -> Result -> Result
  | .skip, r => r
  | .fault, r => r.fault
  | .read bs, r => r.push bs []
  | .write bs, r => r.push [] bs
  | .stop bs, _ => { pending := bs, stopped := true, failed := true }

def calls (es : List Event) := es.map Event.call
def result : List Event -> Result
  | [] => {}
  | e :: es => e.effect.apply (result es)

inductive Step (cap : Nat) : State -> Event -> State -> Prop where
  | failed {n} : Step cap (.start n) (.mk (allocate cap (-1)) .skip) (.diagnostic 0 .done)
  | stdin : Step cap (.start 0) (.mk (allocate cap 1) .skip) (.reading .stdin)
  | paths {n} : Step cap (.start (n+1)) (.mk (allocate cap 1) .skip) (.opening 0 n)
  | missing {i n} : Step cap (.opening i n) (.mk (openFile (Int32.ofNat (i+1)) (-1)) .skip)
      (.diagnostic (Int32.ofNat (i+1)) (files (i+1) n))
  | opened {i n fd} : 0 <= fd ->
      Step cap (.opening i n) (.mk (openFile (Int32.ofNat (i+1)) fd) .skip) (.reading (.file i n fd))
  | eof {src : InputRef} :
      Step cap (.reading src) (.mk (receive cap src.fd 0) .skip) (finish src false)
  | error {src : InputRef} :
      Step cap (.reading src) (.mk (receive cap src.fd (-1)) .skip) (.diagnostic src.index (finish src false))
  | chunk {src : InputRef} {b : UInt8} {bs : Data} : (b :: bs).length <= cap ->
      Step cap (.reading src) (.mk (receive cap src.fd (Int64.ofNat (b :: bs).length)) (.read (b :: bs)))
        (.writing src 0 b bs)
  | sent {src off b bs k} : 0 < k -> k <= (b :: bs).length ->
      Step cap (.writing src off b bs)
        (.mk (send off (b :: bs).length (Int64.ofNat k)) (.write ((b :: bs).take k)))
        (flush src (off+k) ((b :: bs).drop k))
  | blocked {src off b bs r} : r <= 0 ->
      Step cap (.writing src off b bs) (.mk (send off (b :: bs).length r) (.stop (b :: bs)))
        (.diagnostic 0 (finish src true))
  | closed {i n fd} :
      Step cap (.closing i n fd) (.mk (closeFile fd 0) .skip) (files (i+1) n)
  | closeError {i n fd} :
      Step cap (.closing i n fd) (.mk (closeFile fd (-1)) .skip)
        (.diagnostic (Int32.ofNat (i+1)) (files (i+1) n))
  | report {i t} : Step cap (.diagnostic i t) (.mk (Copy.report i) .fault) t
  | free : Step cap .freeing (.mk release .skip) .done

inductive Run (cap : Nat) : State -> List Event -> State -> Prop where
  | nil {s} : Run cap s [] s
  | cons {s e t es u} : Step cap s e t -> Run cap t es u -> Run cap s (e :: es) u

def Complete (cap : Nat) (s : State) (cs : Calls) (r : Result) :=
  exists es, Run cap s es .done /\ calls es = cs /\ result es = r

variable {cap : Nat} {s t u : State} {es rest : List Event} {e : Event} {cs : Calls} {r : Result}

theorem Run.append (h : Run cap s es t) (k : Run cap t rest u) : Run cap s (es ++ rest) u := by
  induction h with
  | nil => exact k
  | cons head _ ih => exact .cons head (ih k)

theorem Complete.prepend (h : Complete cap t cs r) (step : Step cap s e t) :
    Complete cap s (e.call :: cs) (e.effect.apply r) := by
  let .intro es (.intro run (.intro eq obs)) := h
  subst cs r
  exact .intro (e :: es) (.intro (.cons step run) (.intro rfl rfl))

end Gnosis.Verifier.Stream.Copy.Environment
