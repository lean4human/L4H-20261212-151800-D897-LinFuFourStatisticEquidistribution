import LFPermParts
import LFPermRelabel
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {s u v e l r p : List Nat} {w a b c : Word} {m x y : Nat} {i : Letter}

def pGroup (s : List Nat) (w : Word) (m : Nat) (u v : List Nat) :=
  (permSet (s ++ [m]) (w ++ [M])).filter (PSide m u v)

def pTotal (s : List Nat) (w : Word) (m : Nat) (q : Int) (f : Nat → Int)
    (u v : List Nat) : Int :=
  ∑ p ∈ pGroup s w m u v, q ^ permRmax p * f (permRmin p)

theorem mem_pGroup (hd : DecValues (s ++ [m])) :
    p ∈ pGroup s w m u v ↔ ∃ l r, p = l ++ m :: r ∧ PPart s w m l r ∧ u ⊆ l ∧ v ⊆ r := by
  rw [pGroup,Finset.mem_filter,mem_permSet]
  constructor
  · rintro ⟨⟨hp,ha,hw⟩,l,r,rfl,hu,hv⟩
    have h := joinPerm.mp hp
    rw [List.map_append,List.map_singleton] at hw
    exact ⟨l,r,rfl,⟨h,hp.nodup_iff.mpr hd.nd,
      fun _ hx => decMin hd _ (h.mem_iff.mp (List.mem_append_left _ hx)),
      fun _ hx => decMin hd _ (h.mem_iff.mp (List.mem_append_right _ hx)),
      ha,List.append_inj_left' hw rfl⟩,hu,hv⟩
  · rintro ⟨l,r,rfl,h,hu,hv⟩
    exact ⟨⟨joinPerm.mpr h.part,h.av,by rw [List.map_append,List.map_singleton,h.wd,
      permLetter_min h.nd h.ml]⟩,l,r,rfl,hu,hv⟩

theorem pTotal_start (hd : DecValues (s ++ [m])) (hl : s.length = w.length)
    (q : Int) (f : Nat → Int) : pTotal s w m q f [] [] = permSum q w f := by
  rw [permSum_eq q w f hd (by simp [hl]),pTotal,pGroup]
  have he : ∀ p ∈ permSet (s ++ [m]) (w ++ [M]), PSide m [] [] p := by
    intro p hp
    obtain ⟨l,r,h⟩ := List.mem_iff_append.mp ((mem_permSet.mp hp).1.mem_iff.mpr
      (show m ∈ s ++ [m] by simp))
    exact ⟨l,r,h,by simp,by simp⟩
  rw [Finset.filter_true_of_mem he]

theorem pTotal_split (hd : DecValues (s ++ [m])) (q : Int) (f : Nat → Int)
    (ht : PTrace s w u v (x :: e) a b (i :: c)) :
    pTotal s w m q f u v = pTotal s w m q f (u ++ [x]) v + pTotal s w m q f u (v ++ [x]) := by
  unfold pTotal pGroup
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h := (mem_permSet.mp hp).1
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (h.mem_iff.mpr (show m ∈ s ++ [m] by simp))
  have hnd := h.nodup_iff.mpr hd.nd
  have hmem := List.mem_append.mp ((joinPerm.mp h).mem_iff.mpr (ht.part.mem_iff.mpr
    (show x ∈ u ++ v ++ x :: e by simp)))
  have hsep : x ∈ l → x ∈ r → False :=
    fun hl hr => (List.pairwise_append.mp hnd).2.2 _ hl _ (List.mem_cons_of_mem _ hr) rfl
  rcases hmem with hl | hr
  · simp [PSide.atPart hnd,hl,show x ∉ r from hsep hl]
  · simp [PSide.atPart hnd,hr,show x ∉ l from fun h => hsep h hr]

theorem pTotal_zero (hd : DecValues (s ++ [m])) (q : Int) (f : Nat → Int)
    (h : ∀ l r, PPart s w m l r → u ⊆ l → v ⊆ r → False) :
    pTotal s w m q f u v = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨l,r,_,ht,hu,hv⟩ := (mem_pGroup hd).mp hp
  exact False.elim (h l r ht hu hv)

theorem PPart.finished (h : PPart s w m l r)
    (ht : PTrace s w u v [] a b []) (hu : u ⊆ l) (hv : v ⊆ r) :
    l.Perm u ∧ r.Perm v := by
  have hp : (l ++ r).Perm (u ++ v) := by simpa using h.part.trans ht.part
  have hl := permNdLeft h.nd
  have hr := (List.nodup_cons.mp (permNdRight h.nd)).2
  have du : DecValues u := by simpa using ht.dl
  have dv : DecValues v := by simpa using ht.dr
  rw [List.perm_ext_iff_of_nodup hl du.nd,List.perm_ext_iff_of_nodup hr dv.nd]
  constructor
  · intro x
    refine ⟨fun hx => ?_,fun hx => hu hx⟩
    rcases List.mem_append.mp (hp.mem_iff.mp (List.mem_append_left _ hx)) with he | he
    · exact he
    · exact False.elim (h.sep hx (hv he))
  · intro x
    refine ⟨fun hx => ?_,fun hx => hv hx⟩
    rcases List.mem_append.mp (hp.mem_iff.mp (List.mem_append_right _ hx)) with he | he
    · exact False.elim (h.sep (hu he) hx)
    · exact he

end
end LinFu
