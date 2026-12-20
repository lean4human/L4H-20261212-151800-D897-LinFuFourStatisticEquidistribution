import LFShuffle

namespace LinFu

open Letter

theorem shSum_mul (k : Int) (w : Word) (f : Word → Word → Int) :
    shSum w (fun b c => k * f b c) = k * shSum w f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [shSum]
    · exact ih (fun b c => f b (T :: c))
    · exact ih (fun b c => f (M :: b) c)
    · rw [ih (fun b c => f (D :: b) c), ih (fun b c => f b (D :: c)), Int.mul_add]

theorem splitSum_add (w : Word) (f g : Word → Word → Word → Int) :
    splitSum w (fun a b c => f a b c + g a b c) = splitSum w f + splitSum w g := by
  induction w generalizing f g with
  | nil => simp [splitSum]
  | cons x w ih =>
    cases x <;> simp only [splitSum]
    · rw [shSum_add w (f []) (g []), ih (fun a => f (T :: a)) (fun a => g (T :: a))]
      rw [Int.add_assoc, Int.add_left_comm (shSum w (g [])), ← Int.add_assoc]
    · exact ih (fun a => f (M :: a)) (fun a => g (M :: a))
    · exact ih (fun a => f (D :: a)) (fun a => g (D :: a))

theorem splitSum_mul (k : Int) (w : Word) (f : Word → Word → Word → Int) :
    splitSum w (fun a b c => k * f a b c) = k * splitSum w f := by
  induction w generalizing f with
  | nil => simp [splitSum]
  | cons x w ih =>
    cases x <;> simp only [splitSum]
    · rw [shSum_mul k w (f []), ih (fun a => f (T :: a)), Int.mul_add]
    · exact ih (fun a => f (M :: a))
    · exact ih (fun a => f (D :: a))

theorem shSum_agree (w : Word) {f g : Word → Word → Int}
    (h : ∀ b c, T ∉ b → M ∉ c → b.length + c.length = w.length →
      (M ∈ w → 0 < b.length) → f b c = g b c) :
    shSum w f = shSum w g := by
  induction w generalizing f g with
  | nil => exact h [] [] (by simp) (by simp) rfl (by simp)
  | cons x w ih =>
    cases x <;> simp only [shSum]
    · apply ih
      intro b c hb hc hl hm
      exact h b (T::c) hb (by simp [hc]) (by simp <;> omega) (by simpa using hm)
    · apply ih
      intro b c hb hc hl hm
      exact h (M::b) c (by simp [hb]) hc (by simp <;> omega) (by simp)
    · congr 1
      · apply ih
        intro b c hb hc hl hm
        exact h (D::b) c (by simp [hb]) hc (by simp <;> omega) (by simp)
      · apply ih
        intro b c hb hc hl hm
        exact h b (D::c) hb (by simp [hc]) (by simp <;> omega) (by simpa using hm)

theorem splitSum_agree (w : Word) {f g : Word → Word → Word → Int}
    (h : ∀ a b c, T ∉ b → M ∉ c → a.length + b.length + c.length + 1 = w.length →
      (M ∈ w → 0 < a.length + b.length) → f a b c = g a b c) :
    splitSum w f = splitSum w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp only [splitSum]
    · congr 1
      · apply shSum_agree
        intro b c hb hc hl hm
        apply h [] b c hb hc (by simp [hl])
        simpa using hm
      · apply ih
        intro a b c hb hc hl _
        exact h (T::a) b c hb hc (by simp <;> omega) (by simp <;> omega)
    · apply ih
      intro a b c hb hc hl _
      exact h (M::a) b c hb hc (by simp <;> omega) (by simp <;> omega)
    · apply ih
      intro a b c hb hc hl _
      exact h (D::a) b c hb hc (by simp <;> omega) (by simp <;> omega)

end LinFu
