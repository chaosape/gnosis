import Runtime.Window

/-! An executable model of the live nodes used by the Linux buffer
service. The most recently allocated live token is at the head.
Retiring a node does not recycle its token. -/
namespace Gnosis.Runtime.Registry
open Gnosis.Runtime.Window (Block)

abbrev Chain := List (Prod Nat Block)

def lookup (i : Nat) : Chain -> Option Block
  | [] => none
  | (j,b) :: xs => if i = j then some b else lookup i xs

/-- Follow the link to the first matching node. A write replaces its
contents. Release links the preceding node directly to its successor. -/
def edit (i : Nat) (value : Option Block) : Chain -> Chain
  | [] => []
  | (j,b) :: xs =>
    if i = j then
      match value with
      | some block => (j,block) :: xs
      | none => xs
    else (j,b) :: edit i value xs

def headerSize : Nat := 56
def sizeMax : Nat := 2^64-1
def intMax : Nat := 2^63-1

inductive Test where
  | positive | room | handle

def tests : List Test := [.positive,.room,.handle]

def Test.eval (next : Nat) (size : Int) : Test -> Bool
  | .positive => 0 < size
  | .room => size.toNat <= sizeMax - headerSize
  | .handle => next <= intMax

def Test.text : Test -> String
  | .positive => "capacity > 0"
  | .room => "(uint64_t)capacity <= SIZE_MAX - sizeof(struct buffer)"
  | .handle => "next <= INT64_MAX"

def allocatable (next : Nat) (size : Int) : Bool := tests.all (Test.eval next size)

def add (next size : Nat) (xs : Chain) : Chain :=
  (next,.mk (List.replicate size 0) 0) :: xs

def valid (issued : Nat) (xs : Chain) : Prop :=
  (xs.map Prod.fst).Nodup /\
    forall pair, List.Mem pair xs -> 0 < pair.1 /\ pair.1 <= issued

def source := String.intercalate "\n" [
  "/* Generated from Runtime.Registry for the Linux buffer service. */",
  "_Static_assert(CHAR_BIT == 8 && sizeof(void *) == 8, \"expected 64-bit Linux ABI\");",
  "_Static_assert(SIZE_MAX == UINT64_MAX && SSIZE_MAX == INT64_MAX, \"wrong transfer widths\");",
  "_Static_assert(_Alignof(struct buffer) == 8 && offsetof(struct buffer, next) == 0 &&",
  "               offsetof(struct buffer, id) == 8, \"wrong buffer link layout\");",
  s!"_Static_assert(sizeof(struct buffer) == {headerSize} && offsetof(struct buffer, data) == {headerSize},",
  "               \"wrong buffer header layout\");",
  "",
  "static int can_allocate_buffer(uint64_t next, int64_t capacity) {",
  "    return " ++ String.intercalate " &&\n           " (tests.map Test.text) ++ ";",
  "}", ""]

end Gnosis.Runtime.Registry
