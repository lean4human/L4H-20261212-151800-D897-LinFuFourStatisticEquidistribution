import LFPermStat

namespace LinFu
open Letter
open scoped Classical
noncomputable section

def DecValues (s : List Nat) := s.Pairwise (· > ·)

theorem DecValues.nd {s : List Nat} (hs : DecValues s) : s.Nodup :=
  List.Pairwise.imp (fun h => Nat.ne_of_gt h) hs

variable {s t p : List Nat} {f g : Nat → Nat}

theorem existsValueMap {α : Type} {l : List α} (hl : l.Nodup)
    (h : l.length = t.length) : ∃ f : α → Nat, l.map f = t := by
  induction l generalizing t with
  | nil =>
    have ht : t = [] := List.length_eq_zero_iff.mp h.symm
    exact ⟨fun _ => 0,by simp [ht]⟩
  | cons x l ih =>
    cases t with
    | nil => simp at h
    | cons y t =>
      obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
      obtain ⟨f,hf⟩ := ih hl (Nat.succ.inj h)
      refine ⟨fun z => if z = x then y else f z,?_⟩
      rw [← hf,List.map_cons,ite_eq_left rfl]
      exact congrArg (List.cons y) (List.map_congr_left fun z hz =>
        by simp only [ite_eq_right (show z ≠ x from fun he => hn (he ▸ hz))])

theorem valueMap_lt (hs : DecValues s) (ht : DecValues (s.map f))
    {x y : Nat} (hx : x ∈ s) (hy : y ∈ s) (h : x < y) : f x < f y := by
  induction s with
  | nil => contradiction
  | cons z s ih =>
    obtain ⟨h1,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨h2,ht⟩ := List.pairwise_cons.mp ht
    rcases List.mem_cons.mp hx with rfl | hx1 <;> rcases List.mem_cons.mp hy with rfl | hy1
    · exact False.elim (Nat.lt_irrefl _ h)
    · exact False.elim (Nat.lt_asymm h (h1 y hy1))
    · exact h2 _ (List.mem_map.mpr ⟨x,hx1,rfl⟩)
    · exact ih hs ht hx1 hy1

theorem undoValueMap (h : (s.map f).map g = s) (hp : p ⊆ s) :
    (p.map f).map g = p := by
  rw [List.map_map] at h ⊢
  have h1 : s.map (g ∘ f) = s.map id := by simpa using h
  have h2 := List.map_eq_map_iff.mp h1
  exact (List.map_congr_left (g := id) fun _ hx => h2 _ (hp hx)).trans (List.map_id _)

theorem permAvoid_of_map (hs : DecValues s) (ht : DecValues (s.map f)) (hp : p ⊆ s)
    (h : permAvoid (p.map f)) : permAvoid p := by
  rintro a b c d x y z t rfl hzx hxy hyt
  have hx : x ∈ s := hp (by simp)
  have hy : y ∈ s := hp (by simp)
  exact h (a.map f) (b.map f) (c.map f) (d.map f) (f x) (f y) (f z) (f t) (by simp)
    (valueMap_lt hs ht (hp (by simp)) hx hzx) (valueMap_lt hs ht hx hy hxy)
    (valueMap_lt hs ht hy (hp (by simp)) hyt)

theorem valueMap_lt_iff (hs : DecValues s) (ht : DecValues (s.map f))
    {x y : Nat} (hx : x ∈ s) (hy : y ∈ s) : f x < f y ↔ x < y := by
  refine ⟨fun h => ?_, valueMap_lt hs ht hx hy⟩
  by_cases he : x = y
  · rw [he] at h
    omega
  by_cases hl : y < x
  · have := valueMap_lt hs ht hy hx hl
    omega
  omega

theorem isTop_map (hs : DecValues s) (ht : DecValues (s.map f)) (hp : p ⊆ s)
    {x : Nat} (hx : x ∈ s) : isTop (p.map f) (f x) ↔ isTop p x := by
  induction p with
  | nil => simp [isTop]
  | cons y p ih =>
    by_cases he : p = []
    · subst p
      have hy : y ∈ s := hp (by simp)
      have one : ∀ a b : Nat, isTop [a] b ↔ a < b := by
        intro a b
        constructor
        · rintro ⟨u,c,h,hc⟩
          have hu : u = [] := List.length_eq_zero_iff.mp (by
            have hl := congrArg List.length h
            simpa using hl.symm)
          subst u
          exact (List.cons.inj h).1 ▸ hc
        · exact fun h => ⟨[],a,rfl,h⟩
      exact (one _ _).trans ((valueMap_lt_iff hs ht hy hx).trans (one _ _).symm)
    · have hm : p.map f ≠ [] := by simpa using he
      change isTop ([f y] ++ p.map f) (f x) ↔ isTop ([y] ++ p) x
      rw [isTop_append [f y] hm,isTop_append [y] he]
      exact ih (fun _ h => hp (List.mem_cons_of_mem _ h))

theorem permLetter_map (hs : DecValues s) (ht : DecValues (s.map f))
    (hp : p.Perm s) {x : Nat} (hx : x ∈ s) :
    permLetter (p.map f) (f x) = permLetter p x := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr hx)
  have h1 := hp.nodup_iff.mpr hs.nd
  have h2 := (hp.map f).nodup_iff.mpr ht.nd
  have hl : l ⊆ s := fun _ h => hp.mem_iff.mp (List.mem_append_left _ h)
  have he : (∀ y ∈ l.map f, f x < y) ↔ ∀ y ∈ l, x < y := by
    simp only [List.forall_mem_map]
    exact forall_congr' fun y => forall_congr' fun hy => valueMap_lt_iff hs ht hx (hl hy)
  rw [List.map_append,List.map_cons] at h2 ⊢
  simp only [permLetter_split h1,permLetter_split h2,he,isTop_map hs ht hl hx]

theorem permIsRmin_map (hs : DecValues s) (ht : DecValues (s.map f))
    (hp : p.Perm s) {x : Nat} (hx : x ∈ s) :
    permIsRmin (p.map f) (f x) ↔ permIsRmin p x := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr hx)
  have h1 := hp.nodup_iff.mpr hs.nd
  have h2 := (hp.map f).nodup_iff.mpr ht.nd
  have hr : r ⊆ s := fun _ h => hp.mem_iff.mp (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  rw [List.map_append,List.map_cons] at h2 ⊢
  rw [permIsRmin_split h1,permIsRmin_split h2,List.forall_mem_map]
  exact forall_congr' fun y => forall_congr' fun hy => valueMap_lt_iff hs ht hx (hr hy)

theorem permIsRmax_map (hs : DecValues s) (ht : DecValues (s.map f))
    (hp : p.Perm s) {x : Nat} (hx : x ∈ s) :
    permIsRmax (p.map f) (f x) ↔ permIsRmax p x := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr hx)
  have h1 := hp.nodup_iff.mpr hs.nd
  have h2 := (hp.map f).nodup_iff.mpr ht.nd
  have hr : r ⊆ s := fun _ h => hp.mem_iff.mp (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  rw [List.map_append,List.map_cons] at h2 ⊢
  rw [permIsRmax_split h1,permIsRmax_split h2,List.forall_mem_map]
  exact forall_congr' fun y => forall_congr' fun hy => valueMap_lt_iff hs ht (hr hy) hx

theorem filterMap_len {P Q : Nat → Bool} (h : ∀ x ∈ p, P (f x) = Q x) :
    ((p.map f).filter P).length = (p.filter Q).length := by
  rw [List.filter_map,List.length_map]
  exact congrArg List.length (List.filter_congr h)

end
end LinFu
