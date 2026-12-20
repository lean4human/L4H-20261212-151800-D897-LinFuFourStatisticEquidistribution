import LFReplace

namespace LinFu

open Letter Finset

def extendSet (v : Word) (x : Letter) := (prewords v).image (· ++ [x])

theorem mem_extendSet (s v : Word) (x y : Letter) :
    s ++ [x] ∈ extendSet v y ↔ s ∈ prewords v ∧ x = y := by
  simp [extendSet, eq_comm]

theorem prewords_T (v : Word) (hv : M ∉ v) :
    prewords (v ++ [T]) = extendSet v T ∪ {v ++ [M]} := by
  ext w
  cases w using List.reverseRecOn with
  | nil => simp [mem_prewords, extendSet]
  | append_singleton s x =>
    rw [mem_union, mem_singleton, mem_extendSet, mem_prewords, mem_prewords,
      replaceMin_snoc]
    by_cases h : M ∈ s
    · have ne : s ≠ v := by rintro rfl; exact hv h
      cases x <;> simp [h, ne]
    · cases x <;> simp [h]

theorem prewords_D (v : Word) :
    prewords (v ++ [D]) = extendSet v D ∪ extendSet v M := by
  ext w
  cases w using List.reverseRecOn with
  | nil => simp [mem_prewords, extendSet]
  | append_singleton s x =>
    rw [mem_union, mem_extendSet, mem_extendSet, mem_prewords, mem_prewords,
      replaceMin_snoc]
    by_cases h : M ∈ s <;> cases x <;> simp [h]

theorem extend_disjoint (v : Word) {x y : Letter} (h : x ≠ y) :
    Disjoint (extendSet v x) (extendSet v y) := by
  apply disjoint_left.mpr
  intro w hw he
  obtain ⟨s, _, rfl⟩ := mem_image.mp hw
  exact h ((mem_extendSet s v x y).mp he).2

theorem sum_extendSet (v : Word) (x : Letter) (F : Word → ℤ) :
    ∑ s ∈ extendSet v x, F s = ∑ s ∈ prewords v, F (s ++ [x]) := by
  apply sum_image
  exact fun _ _ _ _ h => List.append_cancel_right h

end LinFu
