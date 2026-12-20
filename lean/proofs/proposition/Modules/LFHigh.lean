import LFDeltaM
import LFRun

namespace LinFu
open Letter

theorem run_first_high (q : ℤ) (c : Word) (hc : M ∉ c) (f : ℕ → ℤ) :
    run q (T :: c) (high f) = run q (T :: c) f := by
  have h (s : ℕ) :
      c.foldr (step q) (high f) (s+2) = c.foldr (step q) f (s+2) := by
    induction c generalizing s with
    | nil => rfl
    | cons a c ih =>
      have ht : M ∉ c := fun e => hc (List.mem_cons_of_mem _ e)
      cases a with
      | M => exact False.elim (hc (List.mem_cons_self ..))
      | T => exact ih ht (s+1)
      | D => simp only [List.foldr_cons, step, ih ht]
  exact congrArg (q * ·) (h 0)

end LinFu
