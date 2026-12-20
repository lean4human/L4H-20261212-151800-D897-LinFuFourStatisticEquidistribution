import LFDiag

namespace LinFu

open Finset Letter

def marks (f : ℕ → ℤ) := fun i : ℕ => ((i : ℤ)+1) * f i

def subD (q : ℤ) (f : ℕ → ℤ) :=
  fun i : ℕ => ((i : ℤ)+q) * f i + q * pref (marks f) i

theorem diag_add (f g h : ℕ → ℤ) (n : ℕ) :
    diag (fun i => f i + g i) h n = diag f h n + diag g h n := by
  simp only [diag, Int.add_mul, sum_add_distrib]

theorem diag_mul (k : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    diag (fun i => k * f i) g n = k * diag f g n := by
  simp only [diag, Int.mul_assoc, mul_sum]

theorem diag_subD (q : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    diag (subD q f) g n = diag (marks f) g n + (q-1) * diag f g n +
      q * pref (diag (marks f) g) n := by
  have e : subD q f = fun i => (marks f i + (q-1)*f i) + q * pref (marks f) i := by
    funext i
    unfold subD marks
    ring
  rw [e, diag_add, diag_add, diag_mul, diag_mul, diag_pref_left]

theorem diag_D (q : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    subD q (diag f g) n =
    diag (subD q f) g n + diag f (subD q g) n + (1-q) * diag f g n := by
  have h : ∀ j, diag (marks f) g j + diag (marks g) f j = marks (diag f g) j := by
    intro j
    rw [diag_comm (marks g)]
    exact diag_weight f g j
  have p : pref (diag (marks f) g) n + pref (diag (marks g) f) n =
      pref (marks (diag f g)) n := by
    unfold pref
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => h j
  rw [diag_comm f (subD q g), diag_subD, diag_subD, diag_comm g f]
  change ((n : ℤ)+q)*diag f g n + q*pref (marks (diag f g)) n = _
  rw [← p]
  have hn := h n
  change _ = ((n : ℤ)+1)*diag f g n at hn
  rw [show diag (marks f) g n = ((n : ℤ)+1)*diag f g n - diag (marks g) f n by omega]
  ring

def lift2 (f : ℕ → ℤ) : ℕ → ℤ
  | 0 | 1 => 0
  | n+2 => f n

def tail2 (f : ℕ → ℤ) (i : ℕ) := f (i+2)

def delta (f g : ℕ → ℤ) := lift2 (diag (tail2 f) (tail2 g))

theorem delta_D (q : ℤ) (f g : ℕ → ℤ) :
    step q D (delta f g) = fun i =>
      delta (step q D f) g i + delta f (step q D g) i + (1-q) * delta f g i := by
  funext i
  rcases i with _|_|i
  · simp [step, delta, lift2]
  · simp [step, delta, lift2]
  · exact diag_D q (tail2 f) (tail2 g) i

theorem delta_T (q : ℤ) (f g : ℕ → ℤ) :
    step q T (delta f g) = fun i =>
      g 2 * lift2 (tail2 f) i + delta f (step q T g) i := by
  funext i
  rcases i with _|_|i
  · simp [step, delta, lift2]
  · simp [step, delta, lift2, diag]
  · change diag (tail2 f) (tail2 g) (i+1) = g 2 * tail2 f i +
      diag (tail2 f) (fun j => tail2 g (j+1)) i
    rw [diag_succ, Int.mul_comm]
    rfl

end LinFu
