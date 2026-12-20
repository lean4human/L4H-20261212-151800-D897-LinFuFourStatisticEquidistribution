import LFTailBasic
namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {p u v : List Nat} {x : Nat} {w c : Word} {t : Letter}

theorem tail_perm_iff :
    (p ++ [x]).Perm (u ++ x :: v) ↔ p.Perm (u ++ v) := by
  have hp : (p ++ [x]).Perm (x :: p) := by
    simp
  have hu : (u ++ x :: v).Perm (x :: (u ++ v)) := List.perm_middle
  constructor
  · intro h
    exact List.Perm.cons_inv (hp.symm.trans (h.trans hu))
  · exact fun h => hp.trans ((h.cons x).trans hu.symm)

theorem tail_map (hn : (p ++ [x]).Nodup) (hp : p.Perm (u ++ v)) :
    (u ++ x :: v).map (permLetter (p ++ [x])) =
      u.map (permLetter p) ++ permLetter (p ++ [x]) x :: v.map (permLetter p) := by
  have hu : u.map (permLetter (p ++ [x])) = u.map (permLetter p) :=
    List.map_congr_left fun y hy => permLetter_left hn (hp.symm.subset (by simp [hy]))
  have hv : v.map (permLetter (p ++ [x])) = v.map (permLetter p) :=
    List.map_congr_left fun y hy => permLetter_left hn (hp.symm.subset (by simp [hy]))
  rw [List.map_append, List.map_cons, hu,hv]

theorem tail_less (hs : DecValues (u ++ x :: v)) :
    (∀ y ∈ u, x < y) ∧ (∀ y ∈ v, y < x) := by
  obtain ⟨_,hr,h⟩ := List.pairwise_append.mp hs
  exact ⟨fun y hy => h y hy x (by simp), (List.pairwise_cons.mp hr).1⟩

theorem tail_last_large (hs : DecValues (u ++ x :: v)) (hv : v ≠ [])
    (hp : p.Perm (u ++ v)) (he : permLetter (p ++ [x]) x ≠ T) :
    tailEnd u p := by
  cases p using List.reverseRecOn with
  | nil =>
    have h := hp.length_eq
    simp at h
    exact False.elim (hv (List.length_eq_zero_iff.mp (by omega)))
  | append_singleton l y =>
    rw [tailEnd_snoc]
    have hm := hp.subset (show y ∈ l ++ [y] by simp)
    rcases List.mem_append.mp hm with h | h
    · exact h
    · exact False.elim (he ((permLetter_T _ _).mpr
        ⟨l,y,[],by simp,(tail_less hs).2 _ h⟩))

theorem tail_D (hs : DecValues (u ++ x :: v)) (hv : v ≠ [])
    (hp : p.Perm (u ++ v)) (he : tailEnd u p) (hn : (p ++ [x]).Nodup) :
    permLetter (p ++ [x]) x = D := by
  have ht : ¬ isTop p x := by
    rintro ⟨l,y,rfl,hxy⟩
    exact Nat.lt_asymm hxy ((tail_less hs).1 _ (tailEnd_snoc.mp he))
  have hm : ¬ ∀ y ∈ p, x < y := by
    intro h
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil v hv
    exact Nat.lt_asymm ((tail_less hs).2 _ hy) (h _ (hp.symm.subset (by simp [hy])))
  rw [permLetter_split hn,ite_eq_right ht,ite_eq_right hm]

theorem tail_avoid (hs : DecValues (u ++ x :: v)) (hp : p.Perm (u ++ v))
    (ha : permAvoid p) (he : tailEnd u p) (hw : T ∉ v.map (permLetter p)) :
    permAvoid (p ++ [x]) := by
  have hx : permAvoid [x] := by
    intro a b c d y z r t e
    have h := congrArg List.length e
    simp at h
    omega
  refine permAvoid_append ha hx ?_ ?_
  · intro y hy ht z hz
    have hzx := List.mem_singleton.mp hz
    subst z
    rcases List.mem_append.mp (hp.subset hy) with h | h
    · exact Nat.le_of_lt ((tail_less hs).1 _ h)
    · exact False.elim (hw (List.mem_map.mpr ⟨y,h,ht⟩))
  · rintro a y z b rfl e
    obtain ⟨rfl,_⟩ := List.cons.inj e
    exact Nat.le_of_lt ((tail_less hs).1 _ (tailEnd_snoc.mp he))

theorem tail_snoc (hs : DecValues (u ++ x :: v)) (hv : v ≠ [])
    (hu : u.length = w.length) (hc : T ∉ c) (ht : t ≠ T) :
    p ++ [x] ∈ permSet (u ++ x :: v) (w ++ t :: c) ↔
      p ∈ tailSet (u ++ v) (w ++ c) u ∧ t = D := by
  rw [mem_permSet,mem_tailSet,mem_permSet,tail_perm_iff]
  constructor
  · rintro ⟨hp,ha,hw⟩
    have hn := (tail_perm_iff.mpr hp).nodup_iff.mpr hs.nd
    rw [tail_map hn hp] at hw
    obtain ⟨hu',h⟩ := List.append_inj hw (by simpa only [List.length_map] using hu)
    obtain ⟨h1,h2⟩ := List.cons.inj h
    have he := tail_last_large hs hv hp (h1 ▸ ht)
    exact ⟨⟨⟨hp,permAvoid_left ha,by rw [List.map_append,hu',h2]⟩,he⟩,
      h1.symm.trans (tail_D hs hv hp he hn)⟩
  · rintro ⟨⟨⟨hp,ha,hw⟩,he⟩,rfl⟩
    have hn := (tail_perm_iff.mpr hp).nodup_iff.mpr hs.nd
    rw [List.map_append] at hw
    obtain ⟨hu',hv'⟩ := List.append_inj hw (by simpa only [List.length_map] using hu)
    exact ⟨hp,tail_avoid hs hp ha he (hv' ▸ hc),by rw [tail_map hn hp,tail_D hs hv hp he hn,hu',hv']⟩

end
end LinFu
