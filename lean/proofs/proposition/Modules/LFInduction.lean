import LFFinalM
import LFPermHead
import LFPreSum

namespace LinFu
open Letter

theorem no_internal (q : ℤ) (v : Word) (ih : UpTo q v)
    (hv : M ∉ v) (x : Letter) (hx : x ≠ M) (f : ℕ → ℤ) :
    permSum q (v ++ [x]) f = run q (v ++ [x]) f := by
  rw [permSum_head q v x hx hv f, run_snoc]
  cases x with
  | M => exact (hx rfl).elim
  | T => rw [only_T v hv, Finset.sum_singleton, ih v le_rfl]
  | D =>
    rw [only_D, ← sum_prewords q v hv f]
    apply Finset.sum_congr rfl
    intro s hs
    apply ih
    exact ((mem_wordsOfLen s v.length).mp (Finset.mem_filter.mp hs).1).le

theorem word_equality (q : ℤ) (w : Word) (f : ℕ → ℤ) :
    permSum q w f = run q w f := by
  induction hn : w.length using Nat.strong_induction_on generalizing w f with
  | h n ih =>
    cases w using List.reverseRecOn with
    | nil => rw [permSum_nil, run_empty]
    | append_singleton v x =>
      have h : UpTo q v := by
        intro s hs g
        simp only [List.length_append, List.length_cons, List.length_nil] at hn
        exact ih s.length (by omega) s g rfl
      cases x with
      | M => exact final_M q v h f
      | T =>
        by_cases hv : M ∈ v
        · exact internal_T q v h hv f
        · exact no_internal q v h hv T (by decide) f
      | D =>
        by_cases hv : M ∈ v
        · exact internal_D q v h hv f
        · exact no_internal q v h hv D (by decide) f

end LinFu
