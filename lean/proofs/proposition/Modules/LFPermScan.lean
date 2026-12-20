import LFPermTrace
import LFShuffle

namespace LinFu
open Letter
variable {s u v e A B C : List Nat} {w a b c d : Word} {x y : Nat} {i : Letter}

structure PScan (s : List Nat) (w : Word) (G : List Nat → List Nat → Int)
    (F : Word → Word → Word → Int) (z : Int) : Prop where
  split : ∀ {u v e a b c x i}, PTrace s w u v (x :: e) a b (i :: c) →
    G u v = G (u ++ [x]) v + G u (v ++ [x])
  first : ∀ {u e a c x i}, PTrace s w u [] (x :: e) a [] (i :: c) →
    i ≠ T → G u [x] = 0
  noT : ∀ {u v e a b c x y}, PTrace s w u (y :: v) (x :: e) a b (T :: c) →
    G (u ++ [x]) (y :: v) = 0
  noM : ∀ {u v e a b c x}, PTrace s w u v (x :: e) a b (M :: c) →
    G u (v ++ [x]) = 0
  base : ∀ {u a}, PTrace s w u [] [] a [] [] → G u [] = z
  done : ∀ {A B C a b c y}, PTrace s w (A ++ B) (y :: C) [] (a ++ b) (T :: c) [] →
    A.length = a.length → (∀ x ∈ A, y < x) → (∀ x ∈ B, x < y) →
    T ∉ b → M ∉ c → G (A ++ B) (y :: C) = F a b c

variable {G : List Nat → List Nat → Int} {F : Word → Word → Word → Int} {z : Int}

theorem PScan.sh (h : PScan s w G F z)
    (ht : PTrace s w (A ++ B) (y :: C) e (a ++ b) (T :: c) d)
    (hl : A.length = a.length) (ha : ∀ x ∈ A, y < x) (hb : ∀ x ∈ B, x < y)
    (hbt : T ∉ b) (hcm : M ∉ c) :
    G (A ++ B) (y :: C) = shSum d (fun b' c' => F a (b ++ b') (c ++ c')) := by
  induction d generalizing B C b c e with
  | nil =>
    have he := List.length_eq_zero_iff.mp ht.le
    subst e
    simpa [shSum] using h.done ht hl ha hb hbt hcm
  | cons i d ih =>
    cases e with
    | nil => have := ht.le; simp at this
    | cons x e =>
      have hx : x < y := (decAppend ht.dr).2.2 _ (by simp) _ (by simp)
      have left (hi : i ≠ T) :
          G (A ++ B ++ [x]) (y :: C) =
          shSum d (fun b' c' => F a (b ++ i :: b') (c ++ c')) := by
        have h1 := ht.left
        rw [List.append_assoc,List.append_assoc] at h1
        have h2 := ih h1 (by simp [hx,or_imp,forall_and]; exact hb) (by simp [hbt,hi.symm]) hcm
        simpa only [List.append_assoc,List.singleton_append] using h2
      have right (hi : i ≠ M) :
          G (A ++ B) (y :: C ++ [x]) =
          shSum d (fun b' c' => F a (b ++ b') (c ++ i :: c')) := by
        have h1 := ht.right
        rw [List.cons_append,List.cons_append] at h1
        have h2 := ih h1 hb hbt (by simp [hcm,hi.symm])
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2
      rw [h.split ht]
      cases i with
      | T => rw [h.noT ht,Int.zero_add]; exact right (by decide)
      | M => rw [h.noM ht,Int.add_zero]; exact left (by decide)
      | D => rw [left (by decide),right (by decide)]; rfl

theorem PScan.go (h : PScan s w G F z) (ht : PTrace s w A [] e a [] d) :
    G A [] = z + splitSum d (fun a' b c => F (a ++ a') b c) := by
  induction d generalizing A a e with
  | nil =>
    have he := List.length_eq_zero_iff.mp ht.le
    subst e
    simpa [splitSum] using h.base ht
  | cons i d ih =>
    cases e with
    | nil => have := ht.le; simp at this
    | cons x e =>
      have hl := ih ht.left
      rw [h.split ht,hl]
      simp only [List.append_assoc,List.singleton_append,List.nil_append]
      cases i with
      | T =>
        have hh := h.sh (A := A) (B := []) (C := []) (b := []) (c := []) (a := a)
          (y := x) (e := e) (d := d) (by simpa using ht.right) ht.lu
          (fun _ hx => (decAppend ht.dl).2.2 _ hx _ (by simp)) (by simp) (by simp) (by simp)
        simp only [List.append_nil,List.nil_append] at hh
        rw [hh,splitSum]
        simp only [List.append_nil]
        omega
      | M => rw [h.first ht (by decide),Int.add_zero]; rfl
      | D => rw [h.first ht (by decide),Int.add_zero]; rfl

end LinFu
