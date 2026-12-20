import LFRow
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LinFu

open Letter Finset

theorem step_add (q : ℤ) (a : Letter) (f g : ℕ → ℤ) :
    step q a (fun s => f s + g s) = fun s => step q a f s + step q a g s := by
  funext s
  cases a <;> rcases s with _|_|s <;>
    simp [step, Int.mul_add, Finset.sum_add_distrib] <;> omega

theorem step_mul (q k : ℤ) (a : Letter) (f : ℕ → ℤ) :
    step q a (fun s => k * f s) = fun s => k * step q a f s := by
  funext s
  cases a <;> rcases s with _|_|s <;>
    simp [step, Int.mul_add, ← Finset.mul_sum, Int.mul_left_comm k]
  left
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Int.mul_left_comm ..

theorem run_add (q : ℤ) (w : Word) (f g : ℕ → ℤ) :
    run q w (fun s => f s + g s) = run q w f + run q w g := by
  induction w using List.reverseRecOn generalizing f g with
  | nil => exact Int.mul_add ..
  | append_singleton w a ih => rw [run_snoc, step_add, ih, run_snoc, run_snoc]

theorem run_mul (q k : ℤ) (w : Word) (f : ℕ → ℤ) :
    run q w (fun s => k * f s) = k * run q w f := by
  induction w using List.reverseRecOn generalizing f with
  | nil => exact Int.mul_left_comm ..
  | append_singleton w a ih => rw [run_snoc, step_mul, ih, run_snoc]

theorem step_TD (q : ℤ) (f : ℕ → ℤ) (s : ℕ) (hs : 0 < s) :
    step q T (step q D f) s =
      step q D (step q T f) s + step q M (step q T f) s := by
  rcases s with _|_|s
  · omega
  · simp [step]
  · have e : (∑ i ∈ range (s+1), ((i : ℤ)+1) * f (i+2)) =
        (∑ i ∈ range s, ((i : ℤ)+1) * f (i+3)) + ∑ i ∈ range (s+1), f (i+2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => f (i+2))]
      simp only [Nat.add_assoc, Nat.reduceAdd, Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_add, one_mul,
        Int.add_mul, Finset.sum_add_distrib]
      omega
    simp only [step, Nat.add_assoc, Nat.reduceAdd]
    rw [e]
    simp only [Nat.cast_add, Nat.cast_one, Int.add_mul, one_mul, Int.mul_add]
    omega

end LinFu
