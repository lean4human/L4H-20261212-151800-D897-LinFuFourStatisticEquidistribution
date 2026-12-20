import LFPermScan

namespace LinFu
open Letter

structure PPart (s : List Nat) (w : Word) (m : Nat) (l r : List Nat) : Prop where
  part : (l ++ r).Perm s
  nd : (l ++ m :: r).Nodup
  ml : ∀ y ∈ l, m < y
  mr : ∀ y ∈ r, m < y
  av : permAvoid (l ++ m :: r)
  wd : s.map (permLetter (l ++ m :: r)) = w

variable {s u v e l r p : List Nat} {w a b c : Word} {m x y : Nat} {i : Letter}

theorem joinPerm : (l ++ m :: r).Perm (s ++ [m]) ↔ (l ++ r).Perm s := by
  have h : (s ++ [m]).Perm (m :: s) := by
    simp
  constructor
  · intro hp
    exact (List.perm_middle.symm.trans (hp.trans h)).cons_inv
  · intro hp
    exact List.perm_middle.trans ((hp.cons m).trans h.symm)

theorem PPart.sep (h : PPart s w m l r) {x : Nat} (hx : x ∈ l) (hr : x ∈ r) : False :=
  (List.pairwise_append.mp h.nd).2.2 _ hx _ (List.mem_cons_of_mem m hr) rfl

theorem PPart.loc (h : PPart s w m l r)
    (ht : PTrace s w u v (x :: e) a b (i :: c)) : x ∈ l ∨ x ∈ r :=
  List.mem_append.mp (h.part.mem_iff.mpr (ht.part.mem_iff.mpr (by simp)))

theorem PPart.first (h : PPart s w m l r)
    (ht : PTrace s w u [] (x :: e) a [] (i :: c)) (hu : u ⊆ l) (hx : x ∈ r) :
    i = T := by
  rw [← ht.head h.wd]
  apply permMaxTop h.nd hx (h.mr x hx)
  intro z hz
  have he := ht.part.mem_iff.mp (h.part.mem_iff.mp (List.mem_append_right l hz))
  rw [List.append_nil,List.mem_append,List.mem_cons] at he
  rcases he with hu' | rfl | he
  · exact False.elim (h.sep (hu hu') hz)
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.mp ht.dr).1 _ he)

theorem PPart.noT (h : PPart s w m l r)
    (ht : PTrace s w u (y :: v) (x :: e) a b (T :: c)) (hx : x ∈ l) (hy : y ∈ r) :
    False := by
  have hxy : x < y := (decAppend ht.dr).2.2 y (by simp) x (by simp)
  have hb := ((permAvoid_split h.ml h.mr).mp h.av).2.2
  have he := ht.head h.wd
  rw [permLetter_left h.nd hx] at he
  exact Nat.not_le_of_gt hxy (hb _ hx he _ hy)

theorem PPart.noM (h : PPart s w m l r)
    (ht : PTrace s w u v (x :: e) a b (M :: c)) (hx : x ∈ r) :
    False :=
  permLater h.nd hx (h.mr _ hx) (ht.head h.wd)

def PSide (m : Nat) (u v p : List Nat) : Prop :=
  ∃ l r, p = l ++ m :: r ∧ u ⊆ l ∧ v ⊆ r

theorem PSide.atPart (hd : (l ++ m :: r).Nodup) :
    PSide m u v (l ++ m :: r) ↔ u ⊆ l ∧ v ⊆ r := by
  constructor
  · rintro ⟨l',r',he,hu,hv⟩
    obtain ⟨rfl,rfl⟩ := permUniqueSplit hd he
    exact ⟨hu,hv⟩
  · exact fun h => ⟨l,r,rfl,h⟩

theorem sideAdd (u l : List Nat) (x : Nat) :
    u ++ [x] ⊆ l ↔ u ⊆ l ∧ x ∈ l := by
  constructor
  · exact fun h => ⟨fun _ hx => h (List.mem_append_left _ hx),h (by simp)⟩
  · rintro ⟨hu,hx⟩ y hy
    rcases List.mem_append.mp hy with ha | ha
    · exact hu ha
    · rwa [List.mem_singleton.mp ha]

end LinFu
