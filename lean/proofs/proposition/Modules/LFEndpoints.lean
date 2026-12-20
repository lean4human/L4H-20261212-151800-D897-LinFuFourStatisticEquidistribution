import LFPermFiber

namespace LinFu
open Letter
open scoped Classical

private theorem permFull_last_empty (w : Word) {x : Letter} (hx : x ≠ M) :
    permFull (w ++ [x]) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hperm, _, hw⟩ := mem_permSet.mp hp
  have hn := hperm.nodup_iff.mpr (List.nodup_reverse.mpr List.nodup_range)
  rw [List.length_append, List.length_singleton, permRange, List.range_succ_eq_map,
    List.reverse_cons] at hperm hw
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (hperm.mem_iff.mpr (show 0 ∈ _ by simp))
  have hm : permLetter (l ++ 0 :: r) 0 = M := by
    apply permLetter_min hn
    intro y hy
    exact Nat.pos_of_ne_zero ((List.pairwise_append.mp hn).2.2 y hy 0 (by simp))
  rw [List.map_append, List.map_singleton, hm] at hw
  exact hx (List.cons.inj (List.append_inj_right hw (by simp))).1.symm

theorem pB_last_M (q : ℤ) (w : Word) :
    pB q (w ++ [M]) = permSum q w (fun _ => 1) := by
  simp [pB, permSum, permFiber]

theorem pB_last_T (q : ℤ) (w : Word) : pB q (w ++ [T]) = 0 := by
  rw [pB, permFull_last_empty w (by decide), Finset.sum_empty]

theorem pB_last_D (q : ℤ) (w : Word) : pB q (w ++ [D]) = 0 := by
  rw [pB, permFull_last_empty w (by decide), Finset.sum_empty]

theorem pG_last_D (q : ℤ) (a b : Word) : pG q a (b ++ [D]) = 0 := by
  rw [pG, ← List.append_assoc, permFull_last_empty (a ++ b) (by decide), Finset.sum_empty]

theorem pG_nil (q : ℤ) (a : Word) : pG q a [] = pB q a := by
  rw [pG, List.append_nil, pB, List.take_of_length_le (by simp [permRange])]
  apply Finset.sum_congr rfl
  intro p hp
  have h : p.Perm (permRange a.length) := (mem_permSet.mp hp).1
  exact congrArg (q ^ ·) (h.symm.filter (fun x => decide (permIsRmax p x))).length_eq

end LinFu
