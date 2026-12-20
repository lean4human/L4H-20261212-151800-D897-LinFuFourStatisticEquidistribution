import LFDelta

namespace LinFu

open Finset Letter

def high (f : ℕ → ℤ) := lift2 (tail2 f)

theorem delta_M (q : ℤ) (f g : ℕ → ℤ) :
    step q M (delta f g) = delta (step q M (high f)) g := by
  have h (u : ℕ → ℤ) (n : ℕ) :
      step q M (high u) (n+2) = tail2 u n + q * pref (tail2 u) n := by
    rw [step, sum_range_succ']
    change tail2 u n + q * (pref (tail2 u) n + 0) = _
    rw [Int.add_zero]
  funext s
  rcases s with _|_|s
  · simp [delta, step, lift2]
  · simp [delta, step, lift2]
  · have a : delta f g = high (delta f g) := by
      funext i
      rcases i with _|_|i <;> rfl
    rw [a, h]
    change diag (tail2 f) (tail2 g) s + q * pref (diag (tail2 f) (tail2 g)) s =
      diag (tail2 (step q M (high f))) (tail2 g) s
    have e : tail2 (step q M (high f)) = fun n => tail2 f n + q * pref (tail2 f) n :=
      funext (h f)
    rw [e, diag_add, diag_mul, diag_pref_left]

theorem diag_one (f : ℕ → ℤ) (n : ℕ) :
    diag (fun _ => 1) f n = pref f n := by
  rw [diag_comm]
  simp [diag, pref]

theorem step_M_high (q : ℤ) (f : ℕ → ℤ) (s : ℕ) (h : 0 < s) :
    step q M f s = high f s + q * delta (fun _ => 1) f s + q * f 1 := by
  rcases s with _|_|s
  · omega
  · simp [step, high, lift2, delta]
  · change f (s+2) + q * (∑ i ∈ range (s+1), f (i+1)) =
      f (s+2) + q * diag (fun _ => 1) (tail2 f) s + q * f 1
    rw [diag_one, sum_range_succ']
    simp only [tail2, pref, Nat.add_assoc, Nat.reduceAdd, Int.mul_add, Int.add_assoc]

end LinFu
