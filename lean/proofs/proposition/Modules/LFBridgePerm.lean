import LFBridge
import LFPerm

namespace LinFu
open scoped Classical
variable {n : ℕ}

def frozenPerm (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n,
    j.val = i.val + 1 ∧ j < k ∧ k < l ∧
      π k < π i ∧ π i < π j ∧ π j < π l

theorem entries_nodup (π : Equiv.Perm (Fin n)) : (entries π).Nodup :=
  List.nodup_ofFn.mpr fun _ _ e => π.injective (Fin.ext e)

theorem entries_perm (π : Equiv.Perm (Fin n)) :
    (entries π).Perm (List.range (entries π).length) := by
  rw [entries_length, List.perm_ext_iff_of_nodup (entries_nodup π) List.nodup_range]
  intro a
  rw [entries_mem, List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (π i).isLt
  · intro ha
    exact ⟨π.symm ⟨a, ha⟩, by simp⟩

theorem perm_entries_exists (p : List ℕ) (hl : p.length = n) (ho : permOK p) :
    ∃ π : Equiv.Perm (Fin n), entries π = p := by
  have hp := ho.1
  rw [hl] at hp
  obtain ⟨f,rfl⟩ := exists_entries p hl fun _ h => List.mem_range.mp (hp.mem_iff.mp h)
  have hn : (entries f).Nodup := hp.nodup_iff.mpr List.nodup_range
  have hi : Function.Injective f := by
    intro i j e
    exact List.nodup_ofFn.mp hn (congrArg Fin.val e)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),rfl⟩

theorem bridge_split_iff (p : List ℕ) (i x : ℕ) :
    p[i]? = some x ↔ ∃ a b : List ℕ, p = a ++ x :: b ∧ a.length = i := by
  constructor
  · intro h
    induction p generalizing i with
    | nil => simp at h
    | cons y p ih =>
      cases i with
      | zero =>
        have e : y = x := Option.some.inj h
        exact ⟨[],p,by simp [e],rfl⟩
      | succ j =>
        obtain ⟨a,b,he,hl⟩ := ih j h
        exact ⟨y :: a,b,by rw [he]; rfl,by simp [hl]⟩
  · rintro ⟨a,b,rfl,rfl⟩
    rw [List.getElem?_append_right (by omega)]
    simp

theorem bridge_tail_index (p a b : List ℕ) (x j : ℕ)
    (e : p = a ++ x :: b) (hj : a.length < j) :
    p[j]? = b[j - (a.length + 1)]? := by
  subst p
  rw [List.getElem?_append_right (by omega)]
  have h : j - a.length = j - (a.length + 1) + 1 := by omega
  rw [h]
  rfl

theorem bridge_entries_some (f : Fin n → Fin n) (i : Fin n) :
    (entries f)[i.val]? = some (f i).val := by
  rw [List.getElem?_eq_getElem (by simp), entries_val]

theorem bridge_pattern {p : List ℕ} :
    permAvoid p ↔
    ¬ ∃ i j k l x y z t : ℕ, j = i + 1 ∧ j < k ∧ k < l ∧
        p[i]? = some x ∧ p[j]? = some y ∧ p[k]? = some z ∧ p[l]? = some t ∧
        z < x ∧ x < y ∧ y < t := by
  constructor
  · rintro h ⟨i,j,k,l,x,y,z,t,hij,hjk,hkl,hx,hy,hz,ht,hl⟩
    obtain ⟨a,u,ha,hi⟩ := (bridge_split_iff _ _ _).mp hx
    rw [bridge_tail_index _ _ _ _ _ ha (by omega), show j - (a.length + 1) = 0 by omega] at hy
    cases u with
    | nil => simp at hy
    | cons w v =>
      have hwy : w = y := Option.some.inj hy
      subst w
      have hpair : p = (a ++ [x]) ++ y :: v := by simp [ha]
      have hlen : (a ++ [x]).length = j := by simp [hi,hij]
      rw [bridge_tail_index _ _ _ _ _ hpair (by omega)] at hz
      obtain ⟨b,u,hb,hk⟩ := (bridge_split_iff _ _ _).mp hz
      rw [bridge_tail_index _ _ _ _ _ hpair (by omega),
        bridge_tail_index _ _ _ _ _ hb (by omega)] at ht
      obtain ⟨c,d,hc,_⟩ := (bridge_split_iff _ _ _).mp ht
      exact h a b c d x y z t (by rw [ha,hb,hc]) hl.1 hl.2.1 hl.2.2
  · intro h a b c d x y z t hp hzx hxy hyt
    apply h
    let f := (a ++ [x,y]) ++ b
    let g := (f ++ [z]) ++ c
    refine ⟨a.length, (a ++ [x]).length, f.length, g.length, x,y,z,t, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, hzx,hxy,hyt⟩
    · simp
    · simp [f]
    · simp [g]
    · exact (bridge_split_iff _ _ _).mpr ⟨a,_,hp,rfl⟩
    · exact (bridge_split_iff _ _ _).mpr ⟨a ++ [x],b ++ z :: (c ++ t :: d), by simp [hp],rfl⟩
    · exact (bridge_split_iff _ _ _).mpr ⟨f,c ++ t :: d, by simp [hp,f],rfl⟩
    · exact (bridge_split_iff _ _ _).mpr ⟨g,d, by simp [hp,g,f],rfl⟩

theorem permOK_iff_entries (π : Equiv.Perm (Fin n)) :
    frozenPerm π ↔ permOK (entries π) := by
  rw [permOK, and_iff_right (entries_perm π), bridge_pattern]
  constructor
  · rintro h ⟨i,j,k,l,x,y,z,t,hij,hjk,hkl,hx,hy,hz,ht,hl⟩
    have hln : l < n := by
      obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp ht
      simpa using h
    apply h
    refine ⟨⟨i,by omega⟩,⟨j,by omega⟩,⟨k,by omega⟩,⟨l,hln⟩,hij,hjk,hkl,?_⟩
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hy
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hz
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp ht
    simp only [entries, List.getElem_ofFn] at hl
    exact hl
  · rintro h ⟨i,j,k,l,hij,hjk,hkl,hl⟩
    exact h ⟨i.val,j.val,k.val,l.val,_,_,_,_,hij,hjk,hkl,bridge_entries_some π i,
      bridge_entries_some π j,bridge_entries_some π k,bridge_entries_some π l,hl⟩

end LinFu
