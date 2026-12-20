import LFRun
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

namespace LinFu

open Letter

def replaceMin : Word → Word
  | [] => []
  | T :: v => T :: replaceMin v
  | D :: v => D :: replaceMin v
  | M :: v => T :: v.map (fun l => if l = M then D else l)

def wordsOfLen : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (wordsOfLen n).image (T :: ·) ∪ (wordsOfLen n).image (M :: ·) ∪
      (wordsOfLen n).image (D :: ·)

theorem mem_wordsOfLen (v : Word) (n : ℕ) : v ∈ wordsOfLen n ↔ v.length = n := by
  induction n generalizing v with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    cases v with
    | nil => simp [wordsOfLen]
    | cons x t => cases x <;> simp [wordsOfLen, ih]

def prewords (v : Word) : Finset Word :=
  (wordsOfLen v.length).filter fun s => M ∈ s ∧ replaceMin s = v

theorem replaceMin_length (v : Word) : (replaceMin v).length = v.length := by
  induction v with
  | nil => rfl
  | cons x t ih => cases x <;> simp [replaceMin, ih]

theorem replaceMin_snoc (s : Word) (x : Letter) :
    replaceMin (s ++ [x]) =
      if M ∈ s then replaceMin s ++ [if x = M then D else x]
      else s ++ [if x = M then T else x] := by
  induction s with
  | nil => cases x <;> rfl
  | cons y t ih =>
    cases y <;> simp [replaceMin, ih] <;> split <;> rfl

theorem mem_prewords {s v : Word} :
    s ∈ prewords v ↔ M ∈ s ∧ replaceMin s = v := by
  rw [prewords, Finset.mem_filter]
  constructor
  · exact And.right
  · rintro h
    refine ⟨?_, h⟩
    rw [mem_wordsOfLen, ← h.2, replaceMin_length]

end LinFu
