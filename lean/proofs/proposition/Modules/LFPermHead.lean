import LFPermGroup
import LFHeadWord

namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {s p : List Nat} {m : Nat}

theorem permRmin_head (hn : (m :: p).Nodup) (hm : ∀ x ∈ p, m < x) :
    permRmin (m :: p) = permRmin p + 1 := by
  have he : permIsRmin (m :: p) m := ⟨[],p,rfl,hm⟩
  unfold permRmin
  rw [List.filter_cons_of_pos (by simp [he]),List.length_cons]
  congr 1
  exact congrArg List.length (List.filter_congr fun x hx => by
    exact decide_eq_decide.mpr (permRmin_right (l := [m]) hn hx))

theorem permRmax_head (hn : (m :: p).Nodup) (hm : ∀ x ∈ p, m < x) (hp : p ≠ []) :
    permRmax (m :: p) = permRmax p := by
  have he : ¬ permIsRmax (m :: p) m := by
    intro he
    have h := (permIsRmax_split (l := []) hn).mp he
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil p hp
    exact Nat.lt_asymm (hm x hx) (h x hx)
  unfold permRmax
  rw [List.filter_cons_of_neg (by simp [he])]
  exact congrArg List.length (List.filter_congr fun x hx => by
    exact decide_eq_decide.mpr (permRmax_right (l := [m]) hn hx))

theorem permLastLetter (hd : DecValues (s ++ [m])) (hp : p.Perm (s ++ [m])) :
    permLetter p m = M := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr (show m ∈ s ++ [m] by simp))
  exact permLetter_min (hp.nodup_iff.mpr hd.nd)
    (fun _ hx => decMin hd _ ((joinPerm.mp hp).mem_iff.mp (List.mem_append_left _ hx)))

theorem prepend_mem {u v : Word} (hd : DecValues (s ++ [m]))
    (hp : p ∈ permSet s u) (he : replaceMin u = v) :
    m :: p ∈ permSet (s ++ [m]) (v ++ [M]) := by
  obtain ⟨h1,h2,h3⟩ := mem_permSet.mp hp
  have h : (m :: p).Perm (s ++ [m]) := (joinPerm (l := []) (r := p) (m := m)).mpr h1
  have hm : ∀ x ∈ p, m < x := fun _ hx => decMin hd _ (h1.mem_iff.mp hx)
  exact mem_permSet.mpr ⟨h,(permAvoid_min_cons hm).mpr h2,by
    rw [List.map_append,List.map_singleton,headWord hd h1,h3,he,permLastLetter hd h]⟩

theorem permSum_head_aux (q : ℤ) (v : Word) (x : Letter) (hx : x ≠ M) (hv : M ∉ v)
    (f : ℕ → ℤ) {u : List Nat} {m m' : Nat} (hd : DecValues ((u ++ [m']) ++ [m]))
    (hu : u.length = v.length) :
    permSum q (v ++ [x]) f =
      ∑ s ∈ (wordsOfLen v.length).filter (fun s => replaceMin (s ++ [M]) = v ++ [x]),
        permSum q s (step q T f) := by
  let W := (wordsOfLen v.length).filter (fun s => replaceMin (s ++ [M]) = v ++ [x])
  let S := u ++ [m']
  have hs : DecValues S := (decAppend hd).1
  have hnot : M ∉ v ++ [x] := by simp [hv,Ne.symm hx]
  have hsum : (∑ s ∈ W, permSum q s (step q T f)) =
      ∑ s ∈ W, ∑ p ∈ permSet S (s ++ [M]), q ^ permRmax p * f (permRmin p + 1) := by
    apply Finset.sum_congr rfl
    intro s hs'
    have hl := (mem_wordsOfLen s _).mp (Finset.mem_filter.mp hs').1
    exact permSum_eq q s (step q T f) hs (by simp [S,hu,hl])
  have hdj : Set.PairwiseDisjoint (↑W) (fun w => permSet S (w ++ [M])) := by
    intro y _ z _ hyz
    apply Finset.disjoint_left.mpr
    intro p hy hz
    exact hyz (List.append_cancel_right ((mem_permSet.mp hy).2.2.symm.trans
      (mem_permSet.mp hz).2.2))
  rw [permSum_eq q (v ++ [x]) f hd (by simp [hu]),hsum,← Finset.sum_biUnion hdj]
  symm
  refine Finset.sum_bij (fun p _ => m :: p) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨s,hw,hp'⟩ := Finset.mem_biUnion.mp hp
    exact prepend_mem hd hp' (Finset.mem_filter.mp hw).2
  · intro p _ p' _ h
    exact (List.cons.inj h).2
  · intro p hp
    obtain ⟨hp,ha,hw⟩ := mem_permSet.mp hp
    rw [List.map_append,List.map_singleton] at hw
    have hw' : S.map (permLetter p) = v ++ [x] := List.append_inj_left' hw rfl
    obtain ⟨r,rfl⟩ := permFirst hp (hp.nodup_iff.mpr hd.nd) hw' hnot
    have hr : r.Perm S := (joinPerm (l := []) (r := r) (m := m)).mp hp
    let s := u.map (permLetter r)
    have he : S.map (permLetter r) = s ++ [M] := by
      rw [show S = u ++ [m'] from rfl,List.map_append,List.map_singleton,permLastLetter hs hr]
    have ht : replaceMin (s ++ [M]) = v ++ [x] := by
      rw [← he,← headWord hd hr,hw']
    have hw : s ∈ W := Finset.mem_filter.mpr
      ⟨(mem_wordsOfLen _ _).mpr (by simp [s,hu]),ht⟩
    refine ⟨r,Finset.mem_biUnion.mpr ⟨s,hw,mem_permSet.mpr ⟨hr,?_,he⟩⟩,rfl⟩
    exact permAvoid_right (l := [m]) ha
  · intro p hp
    obtain ⟨s,_,hp'⟩ := Finset.mem_biUnion.mp hp
    have ht := (mem_permSet.mp hp').1
    have hm : ∀ z ∈ p, m < z := fun _ hz => decMin hd _ (ht.mem_iff.mp hz)
    have hn : (m :: p).Nodup := List.nodup_cons.mpr
      ⟨fun h => Nat.lt_irrefl m (hm m h),ht.nodup_iff.mpr hs.nd⟩
    have hne : p ≠ [] := by
      intro h
      have hl := ht.length_eq
      simp [h,S] at hl
    rw [permRmax_head hn hm hne,permRmin_head hn hm]

theorem permSum_head (q : ℤ) (v : Word) (x : Letter) (hx : x ≠ M) (hv : M ∉ v)
    (f : ℕ → ℤ) :
    permSum q (v ++ [x]) f =
      ∑ s ∈ (wordsOfLen v.length).filter (fun s => replaceMin (s ++ [M]) = v ++ [x]),
        permSum q s (step q T f) := by
  let w := permRange (v.length + 2)
  obtain ⟨u,m',m,hw⟩ : ∃ u : List ℕ, ∃ m' m : ℕ, w = (u ++ [m']) ++ [m] := by
    have hl : w.length = v.length + 2 := by simp [w,permRange]
    revert hl
    generalize w = t
    intro hl
    cases t using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton t m =>
      cases t using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton u m' => exact ⟨u,m',m,rfl⟩
  have hd : DecValues ((u ++ [m']) ++ [m]) := hw ▸ decRange _
  have hu : u.length = v.length := by
    have h := congrArg List.length hw
    simp [w,permRange] at h
    omega
  exact permSum_head_aux q v x hx hv f hd hu

end
end LinFu
