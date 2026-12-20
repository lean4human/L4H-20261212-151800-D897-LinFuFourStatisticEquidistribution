import LFLinear

namespace LinFu

open Letter

theorem step_congr_pos (q : ℤ) (a : Letter) {f g : ℕ → ℤ}
    (h : ∀ s, 0 < s → f s = g s) (s : ℕ) (hs : 0 < s) :
    step q a f s = step q a g s := by
  rcases s with _|_|s
  · omega
  · cases a <;> simp [step, h]
  · cases a <;> simp [step, h]

theorem run_congr_pos (q : ℤ) (w : Word) {f g : ℕ → ℤ}
    (h : ∀ s, 0 < s → f s = g s) : run q w f = run q w g := by
  induction w using List.reverseRecOn generalizing f g with
  | nil => simp [run, h]
  | append_singleton w a ih =>
    rw [run_snoc, run_snoc]
    exact ih (step_congr_pos q a h)

theorem run_TD (q : ℤ) (w : Word) (f : ℕ → ℤ) :
    run q (w ++ [T,D]) f =
    run q (w ++ [D,T]) f + run q (w ++ [M,T]) f := by
  have t := run_congr_pos q w (step_TD q f)
  rw [run_add] at t
  simpa only [run, List.foldr_append, List.foldr_cons, List.foldr_nil] using t

end LinFu
