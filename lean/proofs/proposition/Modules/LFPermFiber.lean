import LFPermStat
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Dedup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs

namespace LinFu
open Letter
open scoped Classical
noncomputable section

def permRange (n : Nat) : List Nat := (List.range n).reverse

def permSet (s : List Nat) (w : Word) : Finset (List Nat) :=
  s.permutations.toFinset.filter fun p => permAvoid p ∧ s.map (permLetter p) = w

theorem mem_permSet {p s : List Nat} {w : Word} :
    p ∈ permSet s w ↔ p.Perm s ∧ permAvoid p ∧ s.map (permLetter p) = w := by
  simp [permSet,List.mem_permutations]

def permFull (w : Word) := permSet (permRange w.length) w

theorem mem_permFull {p : List Nat} {w : Word} :
    p ∈ permFull w ↔ permOK p ∧ permWord p = w := by
  rw [permFull,mem_permSet]
  unfold permRange permWord permOK
  constructor
  · rintro ⟨hp,ha,hw⟩
    have he : p.length = w.length := by simpa using hp.length_eq
    rw [he]
    exact ⟨⟨hp.trans (List.reverse_perm _),ha⟩,hw⟩
  · rintro ⟨⟨hp,ha⟩,hw⟩
    have he : p.length = w.length := by simpa using congrArg List.length hw
    rw [← he]
    exact ⟨hp.trans (List.reverse_perm _).symm,ha,hw⟩

def permFiber (w : Word) := permFull (w ++ [M])

theorem mem_permFiber {p : List Nat} {w : Word} :
    p ∈ permFiber w ↔ permOK p ∧ permWord p = w ++ [M] :=
  mem_permFull

def permSum (q : Int) (w : Word) (f : Nat → Int) : Int :=
  ∑ p ∈ permFiber w, q ^ permRmax p * f (permRmin p)

def pB (q : Int) (w : Word) : Int :=
  ∑ p ∈ permFull w, q ^ permRmax p

def permHigh (s p : List Nat) : Nat :=
  (s.filter fun x => decide (permIsRmax p x)).length

def pG (q : Int) (a b : Word) : Int :=
  ∑ p ∈ permFull (a ++ b), q ^ permHigh ((permRange (a ++ b).length).take a.length) p

end
end LinFu
