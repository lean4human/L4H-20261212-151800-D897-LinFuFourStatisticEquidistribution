import LFPermJoin

namespace LinFu
open Letter
open scoped Classical
noncomputable section

theorem permSum_nil (q : Int) (f : Nat → Int) : permSum q [] f = q * f 1 := by
  have hd : DecValues [0] := by simp [DecValues]
  have hf : permSet [0] [M] = {[0]} := by
    apply Finset.ext
    intro p
    rw [mem_permSet,Finset.mem_singleton]
    constructor
    · exact fun h => List.perm_singleton.mp h.1
    · rintro rfl
      refine ⟨.refl _,?_,?_⟩
      · intro a b c d x y z t h
        have hh := congrArg List.length h
        simp at hh
        omega
      · exact congrArg (fun l => [l]) (permLetter_min (l := []) hd.nd (by simp))
  have h1 : permRmax [0] = 1 := by
    have hx : permIsRmax [0] 0 := ⟨[],[],rfl,by simp⟩
    simp [permRmax,hx]
  rw [permSum_eq q [] f hd rfl,List.nil_append,hf,Finset.sum_singleton,h1,
      show permRmin [0] = 1 from permRmin_last (l := []) hd.nd (by simp),pow_one]

variable {s u A B C : List Nat} {w a b c : Word} {m y : Nat}

theorem pTotal_base (hd : DecValues (s ++ [m])) (hl : s.length = w.length)
    (q : Int) (f : Nat → Int) (h : PTrace s w u [] [] a [] []) :
    pTotal s w m q f u [] = q * pB q w * f 1 := by
  have hp : s.Perm u := by simpa using h.part
  have he : permSet u a = permSet s w := by
    apply Finset.ext
    intro l
    simp only [mem_permSet,h.letters, List.map_nil,and_true]
    exact and_congr ⟨fun h => h.trans hp.symm,fun h => h.trans hp⟩ Iff.rfl
  rw [pTotal_join hd h q f (fun l => q ^ permRmax l) (by simp) ?_,he,permSum_nil,
    ← pB_eq q w (decAppend hd).1 hl,← Int.mul_assoc,Int.mul_comm _ q]
  intro l r h1 h2
  have hr : r = [] := List.length_eq_zero_iff.mp h2.length_eq
  subst r
  have hm := (h.pmin hd (mem_permSet.mp h1).1 h2).2.2.1
  refine ⟨fun _ _ _ _ hx => False.elim (by simp at hx),?_⟩
  have he' : permRmaxAbove l [m] = permRmax l :=
    congrArg List.length (List.filter_congr fun x hx => by simp [hm x hx])
  rw [he']

theorem pTotal_done (hd : DecValues (s ++ [m])) (q : Int) (f : Nat → Int)
    (h : PTrace s w (A ++ B) (y :: C) [] (a ++ b) (T :: c) [])
    (hl : A.length = a.length) (ha : ∀ x ∈ A, y < x) (hb : ∀ x ∈ B, x < y)
    (hbt : T ∉ b) (hcm : M ∉ c) :
    pTotal s w m q f (A ++ B) (y :: C) = pG q a b * permSum q (T :: c) f := by
  have dl : DecValues (A ++ B) := by simpa using h.dl
  have dr : DecValues (y :: C) := by simpa using h.dr
  rw [pG_eq q a b dl h.lu,← hl,List.take_left]
  apply pTotal_join hd h q f _ (by simp [hcm])
  intro l r h1 hr
  obtain ⟨hp,_,hw⟩ := mem_permSet.mp h1
  have hm := (h.pmin hd hp hr).2.2.1
  have hy : y ∈ r := hr.mem_iff.mpr (by simp)
  have hu : ∀ z ∈ r, z ≤ y := by
    intro z hz
    rcases List.mem_cons.mp (hr.mem_iff.mp hz) with rfl | hz
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp dr).1 _ hz)
  constructor
  · intro x hx ht z hz
    rcases List.mem_append.mp (hp.mem_iff.mp hx) with hA | hB
    · exact Nat.le_trans (hu z hz) (Nat.le_of_lt (ha x hA))
    · rw [List.map_append] at hw
      have he := (List.append_inj hw (by simp [hl])).2
      exact False.elim (hbt (he ▸ List.mem_map.mpr ⟨x,hB,ht⟩))
  · have hh : permRmaxAbove l (m :: r) = permHigh A l := by
      unfold permRmaxAbove permHigh
      rw [(List.Perm.filter _ hp).length_eq,List.filter_append]
      have he : B.filter (fun x => decide (permIsRmax l x ∧ ∀ z ∈ m :: r, z < x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have hn : ¬ ∀ z ∈ m :: r, z < x :=
          fun hh => Nat.lt_asymm (hb x hx) (hh y (List.mem_cons_of_mem _ hy))
        simp only [decide_eq_true_eq]; exact fun hbad => hn hbad.2
      rw [he,List.append_nil]
      apply congrArg List.length
      apply List.filter_congr
      intro x hx
      have ht : ∀ z ∈ m :: r, z < x := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hm _ (hp.mem_iff.mpr (List.mem_append_left _ hx))
        · exact Nat.lt_of_le_of_lt (hu _ hz) (ha _ hx)
      exact decide_eq_decide.mpr ⟨fun h => h.1,fun h => ⟨h,ht⟩⟩
    rw [hh]

theorem decExists (n : Nat) : ∃ s m, DecValues (s ++ [m]) ∧ s.length = n := by
  cases he : List.range (n + 1) with
  | nil => have := congrArg List.length he; simp at this
  | cons x l =>
    have h := decRange (n + 1)
    rw [permRange,he,List.reverse_cons] at h
    refine ⟨l.reverse,x,h,?_⟩
    have h1 := congrArg List.length he
    simp at h1
    rw [List.length_reverse]; exact h1.symm

end
end LinFu
