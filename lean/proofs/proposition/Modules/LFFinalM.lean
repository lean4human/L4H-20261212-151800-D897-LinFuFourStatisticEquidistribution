import LFChange

namespace LinFu
open Letter

theorem final_M (q : ℤ) (w : Word) (ih : UpTo q w) (f : ℕ → ℤ) :
    permSum q (w ++ [M]) f = run q (w ++ [M]) f := by
  have hc : run q w (fun _ => q * f 1) =
      q * f 1 * run q w (fun _ => 1) := by
    simpa using run_mul q (q * f 1) w (fun _ => 1)
  rw [permSum_split, pB_last_M, ih w le_rfl, splitSum_append, run_snoc,
    run_congr_pos q w (step_M_high q f), run_add, run_add, run_mul, hc]
  simp only [shSum, List.append_nil, reduceCtorEq, ↓reduceIte, Int.add_zero,
    sum_change q w ih]
  ring

end LinFu
