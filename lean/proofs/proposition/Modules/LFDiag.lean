import LFRun
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace LinFu

open Finset

def pref (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i

def diag (f g : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i * g (n-1-i)

theorem diag_succ (f g : ℕ → ℤ) (n : ℕ) :
    diag f g (n+1) = f n * g 0 + diag f (fun j => g (j+1)) n := by
  unfold diag
  rw [sum_range_succ, Int.add_comm]
  simp only [Nat.add_sub_cancel, Nat.sub_self]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have : i < n := mem_range.mp hi
  rw [show n-1-i+1 = n-i by omega]

theorem diag_comm (f g : ℕ → ℤ) (n : ℕ) : diag f g n = diag g f n := by
  unfold diag
  rw [← Finset.sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have : i < n := mem_range.mp hi
  rw [show n-1-(n-1-i)=i by omega, Int.mul_comm]

theorem diag_pref (f g : ℕ → ℤ) (n : ℕ) :
    diag f (pref g) n = pref (diag f g) n := by
  induction n with
  | zero => simp [diag, pref]
  | succ n ih =>
    rw [show pref (diag f g) (n+1) = pref (diag f g) n + diag f g n from sum_range_succ ..,
        ← ih, diag_succ]
    have h : pref g 0 = 0 := by simp [pref]
    rw [h, Int.mul_zero, Int.zero_add]
    unfold diag
    simp only [pref, sum_range_succ, Int.mul_add, Finset.sum_add_distrib]

theorem diag_pref_left (f g : ℕ → ℤ) (n : ℕ) :
    diag (pref f) g n = pref (diag f g) n := by
  rw [diag_comm, diag_pref, show diag g f = diag f g from funext (diag_comm g f)]

theorem diag_weight (f g : ℕ → ℤ) (n : ℕ) :
    diag (fun i => ((i : ℤ)+1) * f i) g n +
    diag f (fun i => ((i : ℤ)+1) * g i) n = ((n : ℤ)+1) * diag f g n := by
  unfold diag
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have : i < n := mem_range.mp hi
  dsimp only
  rw [show ((n-1-i : ℕ) : ℤ) = (n : ℤ)-1-i by omega]
  ring

end LinFu
