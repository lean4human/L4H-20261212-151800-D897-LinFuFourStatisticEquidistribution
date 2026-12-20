import LFPrewords

namespace LinFu
open Letter Finset

private theorem run_swap (q : ℤ) (v : Word) (f : ℕ → ℤ) :
    run q v (step q T (step q D f)) =
      run q v (step q D (step q T f)) + run q v (step q M (step q T f)) := by
  rw [run_congr_pos q v (step_TD q f), run_add]

theorem sum_prewords (q : ℤ) (v : Word) (hv : M ∉ v) (f : ℕ → ℤ) :
    ∑ s ∈ prewords v, run q s (step q T f) = run q v (step q D f) := by
  induction v using List.reverseRecOn generalizing f with
  | nil =>
    have he : prewords [] = ∅ := by simp [prewords, wordsOfLen]
    simp [he, run_empty, step]
  | append_singleton v x ih =>
    have h : M ∉ v := fun he => hv (List.mem_append_left _ he)
    cases x with
    | M => exact (hv (by simp)).elim
    | T =>
      have hd : Disjoint (extendSet v T) {v ++ [M]} := by
        simp [mem_extendSet]
      rw [prewords_T v h, sum_union hd, sum_singleton, sum_extendSet]
      simp only [run_snoc, ih h, run_swap]
    | D =>
      rw [prewords_D, sum_union (extend_disjoint v (by decide)), sum_extendSet,
        sum_extendSet, ← sum_add_distrib]
      simp only [run_snoc, ← run_swap]
      exact ih h (step q D f)

theorem only_T (v : Word) (hv : M ∉ v) :
    (wordsOfLen v.length).filter (fun s => replaceMin (s ++ [M]) = v ++ [T]) =
      {v} := by
  ext s
  rw [mem_filter, mem_singleton, mem_wordsOfLen, replaceMin_snoc]
  by_cases h : M ∈ s
  · have he : s ≠ v := by rintro rfl; exact hv h
    simp [h, he]
  · simp [h]
    exact fun e => congrArg List.length e

theorem only_D (v : Word) :
    (wordsOfLen v.length).filter (fun s => replaceMin (s ++ [M]) = v ++ [D]) =
      prewords v := by
  ext s
  rw [mem_filter, mem_wordsOfLen, replaceMin_snoc, mem_prewords]
  by_cases h : M ∈ s
  · simp only [h, ↓reduceIte, List.append_cancel_right_eq, true_and]
    exact and_iff_right_of_imp fun e => by rw [← e, replaceMin_length]
  · simp [h]

end LinFu
