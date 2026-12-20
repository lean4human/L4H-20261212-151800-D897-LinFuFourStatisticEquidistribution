import LFWord
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs

namespace LinFu

open Finset Letter

def step (q : ℤ) : Letter → (ℕ → ℤ) → ℕ → ℤ
  | T, f, s => f (s+1)
  | M, _, 0 => 0
  | M, f, 1 => q * f 1
  | M, f, s+2 => f (s+2) + q * (∑ i ∈ range (s+1), f (i+1))
  | D, _, 0 => 0
  | D, _, 1 => 0
  | D, f, s+2 => ((s : ℤ)+q) * f (s+2) +
      q * (∑ i ∈ range s, ((i : ℤ)+1) * f (i+2))

def run (q : ℤ) (w : Word) (f : ℕ → ℤ) : ℤ := q * (w.foldr (step q) f) 1

theorem run_empty (q : ℤ) (f : ℕ → ℤ) : run q [] f = q * f 1 := rfl

theorem run_snoc (q : ℤ) (w : Word) (a : Letter) (f : ℕ → ℤ) :
    run q (w ++ [a]) f = run q w (step q a f) := by
  simp [run, List.foldr_append]

end LinFu
