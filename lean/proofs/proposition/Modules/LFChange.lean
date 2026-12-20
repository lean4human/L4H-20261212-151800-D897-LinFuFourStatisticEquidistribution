import LFInternal
import LFHigh
import LFDeltaWord
import LFTail

namespace LinFu
open Letter

private theorem del_agree (k : ℤ) (b : Word) (f g : Word → ℤ)
    (h : ∀ v : Word, v.length ≤ b.length → f v = g v) :
    delSum k b f = delSum k b g := by
  induction b generalizing f g with
  | nil => exact h [] le_rfl
  | cons x b ih =>
    have hu := ih (fun v => f (x :: v)) (fun v => g (x :: v))
      (fun v hv => h _ (by simpa using hv))
    cases x <;> simp only [delSum, hu, ih f g (fun v hv => h v (by simp; omega))]

theorem split_high (q : ℤ) (w : Word) (ih : UpTo q w)
    (v : Word) (hv : v.length ≤ w.length) (f : ℕ → ℤ) :
    run q v (high f) = splitSum v (fun a b c => pG q a b * permSum q (T :: c) f) := by
  rw [← ih v hv, permSum_split, show high f 1 = 0 from rfl, Int.mul_zero, Int.zero_add]
  apply splitSum_agree
  intro a b c _ hc hl _
  have hs : (T :: c).length ≤ w.length := by simp; omega
  rw [ih _ hs, run_first_high q c hc, ih _ hs]

theorem change_weight (q : ℤ) (w : Word) (ih : UpTo q w)
    (a b : Word) (hb : T ∉ b) (hl : a.length + b.length ≤ w.length) :
    pG q a (b ++ [M]) = pG q a b + dWeight q a b (fun _ => 1) := by
  apply sub_eq_iff_eq_add'.mp
  rw [pG_terminal q a b hb]
  apply del_agree
  intro v hv
  have hs : (a ++ v).length ≤ w.length := by simp; omega
  rw [pB_last_M, permSum_split, split_high q w ih _ hs, Int.mul_one]
  omega

theorem sum_change (q : ℤ) (w : Word) (ih : UpTo q w) (f : ℕ → ℤ) :
    (splitSum w fun a b c => pG q a (b ++ [M]) * permSum q (T :: c) f) =
      run q w (high f) + q * run q w (delta (fun _ => 1) f) := by
  rw [split_high q w ih w le_rfl, run_delta, rhsDelta, ← splitSum_add]
  apply splitSum_agree
  intro a b c hb _ hl _
  rw [change_weight q w ih a b hb (by omega), Int.add_mul,
    ih (T :: c) (by simp; omega)]

end LinFu
