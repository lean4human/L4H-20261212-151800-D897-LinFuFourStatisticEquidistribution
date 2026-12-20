import LFBridgeFinal
import LFCountCoeff

namespace LinFu

open Finset Letter

private def countWords : ℕ → Finset Word
 | 0 => {[]}
 | n+1 => ({T,M,D} : Finset Letter).biUnion fun x => (countWords n).image (List.cons x)

private theorem mem_countWords (n : ℕ) (w : Word) :
    w ∈ countWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [countWords]
  | succ n ih =>
    have he (x : Letter) : x ∈ ({T,M,D} : Finset Letter) := by cases x <;> simp
    cases w with
    | nil => simp [countWords]
    | cons a w =>
      rw [countWords, mem_biUnion]
      constructor
      · rintro ⟨b,_,hw⟩
        obtain ⟨v,hv,h⟩ := mem_image.mp hw
        rw [← (List.cons.inj h).2, List.length_cons, (ih _).mp hv]
      · intro h
        exact ⟨a,he a,mem_image.mpr ⟨w,(ih _).mpr (Nat.succ.inj h),rfl⟩⟩

private theorem card_by_word (n : ℕ) (hn : 0 < n)
    (ok : List ℕ → Prop) (word : List ℕ → Word)
    (base right : List ℕ → ℕ) (fiber : Word → Finset (List ℕ))
    (hf : ∀ p w, p ∈ fiber w ↔ ok p ∧ word p = w ++ [.M])
    (he : ∀ p, p.length = n → ok p → ∃ w, word p = w ++ [.M])
    (hl : ∀ p, (word p).length = p.length) (a b c d : ℕ) :
    Nat.card {p : List ℕ // p.length = n ∧ ok p ∧ base p = a ∧
      (word p).count .M = b ∧ right p = c ∧ (word p).count .T = d} =
    ∑ w ∈ (countWords (n-1)).filter (fun w =>
        (w ++ [M]).count M = b ∧ (w ++ [M]).count T = d),
       ((fiber w).filter fun p => base p = a ∧ right p = c).card := by
  let W := (countWords (n-1)).filter (fun w =>
    (w ++ [M]).count M = b ∧ (w ++ [M]).count T = d)
  let F := fun w => (fiber w).filter fun p => base p = a ∧ right p = c
  have hd : Set.PairwiseDisjoint (↑W) F := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro p hi hj
    have h₁ := ((hf p i).mp (mem_filter.mp hi).1).2
    have h₂ := ((hf p j).mp (mem_filter.mp hj).1).2
    exact hij (List.append_cancel_right (h₁.symm.trans h₂))
  have hb (p) : p ∈ W.biUnion F ↔ p.length = n ∧ ok p ∧ base p = a ∧
      (word p).count .M = b ∧ right p = c ∧ (word p).count .T = d := by
    simp only [W,F, mem_biUnion, mem_filter, mem_countWords, hf]
    constructor
    · rintro ⟨w,⟨hwn, hwm,hwt⟩,⟨hok,hwp⟩,hba,hri⟩
      have hz := hl p
      rw [hwp,List.length_append,List.length_singleton] at hz
      rw [hwp]
      exact ⟨by omega,hok,hba,hwm,hri,hwt⟩
    · rintro ⟨hlen,hok,hba,hm,hri,ht⟩
      obtain ⟨w,hw⟩ := he p hlen hok
      have hz := hl p
      rw [hw,List.length_append,List.length_singleton] at hz
      rw [hw] at hm ht
      exact ⟨w,⟨by omega,hm,ht⟩,⟨hok,hw⟩,hba,hri⟩
  refine (Nat.card_congr (Equiv.subtypeEquiv (q := fun p => p ∈ W.biUnion F)
    (Equiv.refl _) fun p => (hb p).symm)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_biUnion hd]

private theorem count_perm_end (n : ℕ) (hn : 0 < n) (p : List ℕ) (hp : p.length = n)
    (ho : permOK p) : ∃ w, permWord p = w ++ [.M] := by
  have hz : 0 ∈ p := ho.1.mem_iff.mpr (List.mem_range.mpr (hp.symm ▸ hn))
  obtain ⟨l,r,h⟩ := List.append_of_mem hz
  have h0 : permLetter p 0 = .M := by
    have hd := ho.1.nodup_iff.mpr List.nodup_range
    rw [h] at hd ⊢
    refine permLetter_min hd ?_
    intro y hy
    have hne : 0 ∉ l := by
      intro ht
      exact (List.nodup_append.mp hd).2.2 0 ht 0 (List.mem_cons_self ..) rfl
    exact Nat.pos_of_ne_zero (by intro e; exact hne (e ▸ hy))
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show p.length ≠ 0 by omega)
  unfold permWord
  rw [hi, List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_singleton,h0]
  exact ⟨_,rfl⟩

theorem counts (h : ∀ (q : ℤ) (w : Word) (f : ℕ → ℤ), permSum q w f = run q w f)
    (n : ℕ) (hn : 0 < n) : ∀ a b c d : ℕ,
    Nat.card {p : List ℕ // p.length = n ∧ permOK p ∧ permRmin p = a ∧
      (permWord p).count .M = b ∧ permRmax p = c ∧ (permWord p).count .T = d} =
    Nat.card {p : List ℕ // p.length = n ∧ InvOK p ∧ invZeros p = a ∧
      (invWord p).count .M = b ∧ invRight p = c ∧ (invWord p).count .T = d} := by
  intro a b c d
  have hi (p : List ℕ) (hp : p.length = n) (ho : InvOK p) :
      ∃ w, invWord p = w ++ [.M] := by
    obtain ⟨z,rfl⟩ := invOK_start ho (by intro he; simp [he] at hp; omega)
    rw [invWord_start]
    exact ⟨_,rfl⟩
  rw [card_by_word n hn permOK permWord permRmin permRmax permFiber
        (fun _ _ => mem_permFiber) (count_perm_end n hn) (by simp [permWord]),
      card_by_word n hn InvOK invWord invZeros invRight invFiber
        mem_invFiber hi invWord_length]
  exact sum_congr rfl (fun w _ => count_word h w a c)

end LinFu
