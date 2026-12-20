import LFPerm

namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {a b c d l r p : List Nat} {x y m : Nat}

theorem permAvoid_left (h : permAvoid (l ++ r)) : permAvoid l := by
  intro a b c d x y z t he
  exact h a b c (d ++ r) x y z t (by simp [he])

theorem permAvoid_right (h : permAvoid (l ++ r)) : permAvoid r := by
  intro a b c d x y z t he
  exact h (l ++ a) b c d x y z t (by simp [he])

theorem permAvoid_min_cons (hm : ∀ x ∈ r, m < x) :
    permAvoid (m :: r) ↔ permAvoid r := by
  constructor
  · exact fun h => permAvoid_right (l := [m]) h
  · intro hr a b c d x y z t he hz hxy ht
    cases a with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      have := hm z (by simp)
      omega
    | cons v a =>
      exact hr a b c d x y z t (List.cons.inj he).2 hz hxy ht

theorem permLetter_T (p : List Nat) (y : Nat) :
    permLetter p y = T ↔ ∃ a x b, p = a ++ x :: y :: b ∧ x < y := by
  rw [permLetter]
  split
  · rename_i h
    obtain ⟨l,r,hp,u,x,rfl,hxy⟩ := h
    exact iff_of_true rfl ⟨u,x,r,by simpa using hp,hxy⟩
  · rename_i h
    constructor
    · split <;> intro hbad <;> contradiction
    · rintro ⟨a,x,b,rfl,hxy⟩
      exact False.elim (h ⟨a ++ [x],b,by simp,a,x,rfl,hxy⟩)

def topsBound (l r : List Nat) : Prop :=
  ∀ y ∈ l, permLetter l y = T → ∀ t ∈ r, t ≤ y

private theorem locateLast (h : l ++ r = a ++ y :: b) :
    (∃ u, l = a ++ y :: u) ∨ y ∈ r := by
  rcases List.append_eq_append_iff.mp h with ⟨s,_,rfl⟩ | ⟨s,hs,he⟩
  · exact .inr (by simp)
  · cases s with
    | nil => exact .inr (by rw [← show y :: b = r from he]; simp)
    | cons z s =>
      obtain ⟨rfl,_⟩ := List.cons.inj he
      exact .inl ⟨s,hs⟩

theorem permAvoid_append (hl : permAvoid l) (hr : permAvoid r)
    (hb : topsBound l r)
    (hcut : ∀ a x y b, l = a ++ [x] → r = y :: b → y ≤ x) :
    permAvoid (l ++ r) := by
  intro a b c d x y z t he hz hxy ht
  rcases List.append_eq_append_iff.mp he with ⟨s,_,hr'⟩ | ⟨s,hl',hs⟩
  · exact hr s b c d x y z t hr' hz hxy ht
  · cases s with
    | nil => exact hr [] b c d x y z t hs.symm hz hxy ht
    | cons v s =>
      obtain ⟨rfl,h1⟩ := List.cons.inj hs
      cases s with
      | nil =>
        have := hcut a x y _ hl' h1.symm
        omega
      | cons w s =>
        obtain ⟨rfl,h2⟩ := List.cons.inj h1
        have hy : y ∈ l := by simp [hl']
        have htop := (permLetter_T l y).2 ⟨a,x,s,hl',hxy⟩
        have hpos : s ++ r = (b ++ z :: c) ++ t :: d := by simpa [List.append_eq] using h2.symm
        rcases locateLast hpos with ⟨u,hu⟩ | hmem
        · exact hl a b c u x y z t (by simp [hl',hu]) hz hxy ht
        · have := hb y hy htop t hmem
          omega

theorem permAvoid_split
    (hml : ∀ x ∈ l, m < x) (hmr : ∀ x ∈ r, m < x) :
    permAvoid (l ++ m :: r) ↔ permAvoid l ∧ permAvoid r ∧ topsBound l r := by
  constructor
  · intro hp
    refine ⟨permAvoid_left hp,(permAvoid_min_cons hmr).mp (permAvoid_right hp),?_⟩
    intro y hy ht t htr
    obtain ⟨a,x,b,he,hxy⟩ := (permLetter_T l y).mp ht
    obtain ⟨c,d,hr⟩ := List.mem_iff_append.mp htr
    exact Nat.le_of_not_lt fun hyt =>
      hp a b c d x y m t (by simp [he,hr]) (hml x (by simp [he])) hxy hyt
  · rintro ⟨hl,hr,hb⟩
    apply permAvoid_append hl ((permAvoid_min_cons hmr).mpr hr)
    · intro y hy ht t htr
      rcases List.mem_cons.mp htr with rfl | htr
      · exact Nat.le_of_lt (hml y hy)
      · exact hb y hy ht t htr
    · intro a x y b he he'
      have := hml x (by simp [he])
      have := (List.cons.inj he').1
      omega

end
end LinFu
