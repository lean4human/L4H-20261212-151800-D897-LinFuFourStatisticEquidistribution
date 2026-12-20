import LFShuffleLinear
import LFDelete
import LFDeltaM

namespace LinFu

open Letter

def dWeight (q : ℤ) (a b : Word) (f : ℕ → ℤ) :=
  delSum (1-q) b fun v => run q (a++v) (high f)

theorem dWeight_M (q : ℤ) (a b : Word) (f : ℕ → ℤ) :
    dWeight q a (b++[M]) f = dWeight q a b (step q M (high f)) := by
  have h : step q M (high f) = high (step q M (high f)) := by
    funext s
    rcases s with _|_|s
    · rfl
    · simp [step, high, lift2]
    · rfl
  unfold dWeight
  rw [delSum_append]
  simp only [delSum, ← List.append_assoc, run_snoc, ← h]

theorem dWeight_D (q : ℤ) (a b : Word) (f : ℕ → ℤ) :
    dWeight q a (b++[D]) f =
      dWeight q a b (step q D f) + (1-q) * dWeight q a b f := by
  have h : step q D (high f) = high (step q D f) := by
    funext s
    rcases s with _|_|s <;> rfl
  unfold dWeight
  rw [delSum_append]
  simp only [delSum, ← List.append_assoc, List.append_nil, run_snoc, h, delSum_add, delSum_mul]

def rhsDelta (q : ℤ) (w : Word) (f g : ℕ → ℤ) :=
  splitSum w fun a b c => dWeight q a b f * run q (T :: c) g

theorem rhsDelta_T (q : ℤ) (w : Word) (f g : ℕ → ℤ) :
    rhsDelta q (w++[T]) f g = rhsDelta q w f (step q T g) +
      run q w (high f) * (q * g 2) := by
  unfold rhsDelta
  rw [splitSum_append]
  have e (c : Word) : run q (T :: (c++[T])) g = run q (T :: c) (step q T g) :=
    run_snoc q (T :: c) T g
  simp only [shSum, List.append_nil, e, ↓reduceIte]
  have hd : dWeight q w [] f = run q w (high f) := by simp [dWeight, delSum]
  rw [hd]
  rfl

theorem rhsDelta_M (q : ℤ) (w : Word) (f g : ℕ → ℤ) :
    rhsDelta q (w++[M]) f g = rhsDelta q w (step q M (high f)) g := by
  unfold rhsDelta
  rw [splitSum_append]
  simp [shSum, dWeight_M]

theorem rhsDelta_D (q : ℤ) (w : Word) (f g : ℕ → ℤ) :
    rhsDelta q (w++[D]) f g =
    rhsDelta q w (step q D f) g + rhsDelta q w f (step q D g) +
      (1-q) * rhsDelta q w f g := by
  have e (c : Word) : run q (T :: (c++[D])) g = run q (T :: c) (step q D g) :=
    run_snoc q (T :: c) D g
  unfold rhsDelta
  rw [splitSum_append]
  simp only [shSum, List.append_nil, e, dWeight_D, Int.add_mul, Int.mul_assoc,
    splitSum_add, splitSum_mul, reduceCtorEq, ↓reduceIte, Int.add_zero]
  ring

theorem run_delta (q : ℤ) (w : Word) (f g : ℕ → ℤ) :
    q * run q w (delta f g) = rhsDelta q w f g := by
  induction w using List.reverseRecOn generalizing f g with
  | nil => simp [run_empty, delta, lift2, rhsDelta, splitSum]
  | append_singleton w a ih =>
    rw [run_snoc]
    cases a with
    | T =>
      rw [delta_T, run_add, run_mul, rhsDelta_T, ← ih]
      unfold high
      ring
    | M => rw [delta_M, rhsDelta_M, ih]
    | D =>
      rw [delta_D, run_add, run_add, run_mul, rhsDelta_D, ← ih, ← ih, ← ih]
      ring

end LinFu
