import LFPermRec
import LFEndpoints
import LFShuffleLinear
import LFRun
import Mathlib.Tactic.Ring

namespace LinFu
open Letter

def UpTo (q : ℤ) (w : Word) : Prop :=
  ∀ v : Word, v.length ≤ w.length → ∀ f, permSum q v f = run q v f

private theorem extend_right (q : ℤ) (w : Word) (ih : UpTo q w)
    (hm : M ∈ w) (x : Letter) (f : ℕ → ℤ) :
    (splitSum w fun a b c => pG q a b * permSum q (T :: (c ++ [x])) f) =
      splitSum w fun a b c => pG q a b * permSum q (T :: c) (step q x f) := by
  apply splitSum_agree
  intro a b c _ _ hl ht
  have := ht hm
  have hs : (T :: c).length + 1 ≤ w.length := by simp; omega
  change pG q a b * permSum q ((T :: c) ++ [x]) f = _
  rw [ih _ (by simpa using hs), run_snoc, ih _ (by omega)]

theorem internal_T (q : ℤ) (w : Word) (ih : UpTo q w)
    (hm : M ∈ w) (f : ℕ → ℤ) :
    permSum q (w ++ [T]) f = run q (w ++ [T]) f := by
  rw [run_snoc, ← ih w le_rfl, permSum_split, permSum_split, splitSum_append]
  simp only [pB_last_T, shSum, List.append_nil, ↓reduceIte, pG_nil,
    Int.mul_zero, Int.zero_mul, Int.zero_add, extend_right q w ih hm]
  have he : permSum q [T] f = q * f 2 := by
    rw [ih [T] (by have := List.length_pos_of_mem hm; simp; omega)]
    rfl
  rw [he, step]
  ring

theorem internal_D (q : ℤ) (w : Word) (ih : UpTo q w)
    (hm : M ∈ w) (f : ℕ → ℤ) :
    permSum q (w ++ [D]) f = run q (w ++ [D]) f := by
  rw [run_snoc, ← ih w le_rfl, permSum_split, permSum_split, splitSum_append]
  simp only [pB_last_D, shSum, List.append_nil, reduceCtorEq, ↓reduceIte, pG_last_D,
    Int.mul_zero, Int.zero_mul, Int.zero_add, Int.add_zero, extend_right q w ih hm]
  rw [step, Int.mul_zero, Int.zero_add]

end LinFu
