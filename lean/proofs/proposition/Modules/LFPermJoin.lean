import LFPermGroup

namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {s u v l r p : List Nat} {w a b : Word} {m : Nat}

theorem PTrace.pmin (hd : DecValues (s ++ [m])) (h : PTrace s w u v [] a b [])
    (hl : l.Perm u) (hr : r.Perm v) :
    (l ++ r).Perm s ∧ (l ++ m :: r).Nodup ∧ (∀ y ∈ l, m < y) ∧ ∀ y ∈ r, m < y := by
  have hp : (l ++ r).Perm s := (hl.append hr).trans (by simpa using h.part.symm)
  exact ⟨hp,(joinPerm.mpr hp).nodup_iff.mpr hd.nd,
    fun _ hx => decMin hd _ (hp.mem_iff.mp (List.mem_append_left _ hx)),
    fun _ hx => decMin hd _ (hp.mem_iff.mp (List.mem_append_right _ hx))⟩

theorem PTrace.word_iff (hd : DecValues (s ++ [m])) (h : PTrace s w u v [] a b [])
    (hl : l.Perm u) (hr : r.Perm v) :
    s.map (permLetter (l ++ m :: r)) = w ↔
    u.map (permLetter l) = a ∧ (v ++ [m]).map (permLetter (m :: r)) = b ++ [M] := by
  obtain ⟨_,hn,ml,mr⟩ := h.pmin hd hl hr
  have h1 : u.map (permLetter (l ++ m :: r)) = u.map (permLetter l) :=
    List.map_congr_left fun _ hx => permLetter_left hn (hl.mem_iff.mpr hx)
  have h2 : v.map (permLetter (l ++ m :: r)) = v.map (permLetter (m :: r)) :=
    List.map_congr_left fun _ hx =>
      permLetter_right hn ml mr (List.mem_cons_of_mem _ (hr.mem_iff.mpr hx))
  have h3 : permLetter (m :: r) m = M := permLetter_min (l := []) (permNdRight hn) (by simp)
  rw [h.letters,h1,h2,List.map_append,List.map_singleton,h3]
  simp

theorem pGroup_elim (hd : DecValues (s ++ [m])) (h : PTrace s w u v [] a b [])
    (hp : p ∈ pGroup s w m u v) :
    ∃ l r, p = l ++ m :: r ∧ l ∈ permSet u a ∧ (m :: r) ∈ permSet (v ++ [m]) (b ++ [M]) := by
  obtain ⟨l,r,rfl,hp,hu,hv⟩ := (mem_pGroup hd).mp hp
  obtain ⟨hl,hr⟩ := hp.finished h hu hv
  obtain ⟨wl,wr⟩ := (h.word_iff hd hl hr).mp hp.wd
  obtain ⟨al,ar,_⟩ := (permAvoid_split hp.ml hp.mr).mp hp.av
  exact ⟨l,r,rfl,mem_permSet.mpr ⟨hl,al,wl⟩,mem_permSet.mpr
    ⟨(joinPerm (l := []) (r := r) (m := m)).mpr hr,(permAvoid_min_cons hp.mr).mpr ar,wr⟩⟩

theorem pGroup_intro (hd : DecValues (s ++ [m])) (h : PTrace s w u v [] a b [])
    (hl : l ∈ permSet u a) (hr : (m :: r) ∈ permSet (v ++ [m]) (b ++ [M]))
    (hb : topsBound l r) : l ++ m :: r ∈ pGroup s w m u v := by
  obtain ⟨hl,al,wl⟩ := mem_permSet.mp hl
  obtain ⟨hr,ar,wr⟩ := mem_permSet.mp hr
  have hr' : r.Perm v := (joinPerm (l := []) (r := r) (m := m)).mp hr
  obtain ⟨hp,hn,ml,mr⟩ := h.pmin hd hl hr'
  exact (mem_pGroup hd).mpr ⟨l,r,rfl,⟨hp,hn,ml,mr,
    (permAvoid_split ml mr).mpr ⟨al,(permAvoid_min_cons mr).mp ar,hb⟩,
    (h.word_iff hd hl hr').mpr ⟨wl,wr⟩⟩,hl.symm.subset,hr'.symm.subset⟩

theorem pGroup_right (hd : DecValues (s ++ [m])) (h : PTrace s w u v [] a b [])
    (hb : M ∉ b) (hr : p ∈ permSet (v ++ [m]) (b ++ [M])) :
    ∃ r, p = m :: r := by
  obtain ⟨hp,_,hw⟩ := mem_permSet.mp hr
  have dv : DecValues v := by simpa using h.dr
  have hv := decAppendMin dv (m := m)
    (fun _ hx => decMin hd _ (h.part.mem_iff.mpr (by simp [hx])))
  rw [List.map_append,List.map_singleton] at hw
  exact permFirst hp (hp.nodup_iff.mpr hv.nd) (List.append_inj_left' hw rfl) hb

theorem pTotal_join (hd : DecValues (s ++ [m])) (h : PTrace s w u v [] a b [])
    (q : Int) (f : Nat → Int) (g : List Nat → Int) (hb : M ∉ b)
    (hjoin : ∀ l r, l ∈ permSet u a → r.Perm v →
      topsBound l r ∧ q ^ permRmaxAbove l (m :: r) = g l) :
    pTotal s w m q f u v = (∑ l ∈ permSet u a, g l) * permSum q b f := by
  have dv : DecValues v := by simpa using h.dr
  have hv := decAppendMin dv (m := m)
    (fun _ hx => decMin hd _ (h.part.mem_iff.mpr (by simp [hx])))
  rw [permSum_eq q b f hv (by simp [h.lv]),Finset.sum_mul_sum,← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun lr _ => lr.1 ++ lr.2)
  · rintro ⟨l,p⟩ hp
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
    obtain ⟨r,rfl⟩ := pGroup_right hd h hb hr
    exact pGroup_intro hd h hl hr (hjoin l r hl ((joinPerm (l := []) (r := r) (m := m)).mp (mem_permSet.mp hr).1)).1
  · rintro ⟨l,p⟩ hp ⟨l',p'⟩ hp' he
    have hl := (mem_permSet.mp (Finset.mem_product.mp hp).1).1
    have hl' := (mem_permSet.mp (Finset.mem_product.mp hp').1).1
    exact Prod.ext (List.append_inj_left he (hl.length_eq.trans hl'.length_eq.symm))
      (List.append_inj_right he (hl.length_eq.trans hl'.length_eq.symm))
  · intro p hp
    obtain ⟨l,r,rfl,hl,hr⟩ := pGroup_elim hd h hp
    exact ⟨(l,m :: r),Finset.mem_product.mpr ⟨hl,hr⟩,rfl⟩
  · rintro ⟨l,p⟩ hp
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
    obtain ⟨r,rfl⟩ := pGroup_right hd h hb hr
    have hpr : r.Perm v := (joinPerm (l := []) (r := r) (m := m)).mp (mem_permSet.mp hr).1
    obtain ⟨_,hn,ml,_⟩ := h.pmin hd (mem_permSet.mp hl).1 hpr
    simp only [permRmin_split hn ml,permRmax_join hn,pow_add,(hjoin _ _ hl hpr).2,Int.mul_assoc]

end
end LinFu
