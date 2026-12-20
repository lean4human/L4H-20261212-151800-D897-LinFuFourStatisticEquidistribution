import LFTailSnoc
namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {p u v s : List Nat} {x : Nat} {w c : Word} {t : Letter}

theorem tail_bound (he : tailEnd u p) {y : Nat} (hy : permIsRmax p y) :
    ∃ x ∈ u, x ≤ y := by
  obtain ⟨l,x,rfl,hx⟩ := he
  obtain ⟨a,b,h,hb⟩ := hy
  refine ⟨x,hx,?_⟩
  cases b using List.reverseRecOn with
  | nil =>
    have hxy : x = y := by simpa using congrArg List.getLast? h
    exact hxy.le
  | append_singleton b z =>
    have h' : l ++ [x] = (a ++ y :: b) ++ [z] := by simpa using h
    have hxz : x = z := List.mem_singleton.mp
      (tailEnd_snoc.mp (show tailEnd [z] (l ++ [x]) from ⟨_,z,h',by simp⟩))
    exact Nat.le_of_lt (hb x (by simp [hxz]))

theorem tail_high_all (hp : p.Perm (u ++ v)) (he : tailEnd u p)
    (hs : DecValues (u ++ v)) : permHigh u p = permRmax p := by
  have hv : ∀ x ∈ v, ¬ permIsRmax p x := by
    intro x hx h
    obtain ⟨y,hy,hxy⟩ := tail_bound he h
    exact Nat.not_lt_of_le hxy ((List.pairwise_append.mp hs).2.2 _ hy _ hx)
  unfold permHigh permRmax
  rw [(hp.filter _).length_eq,List.filter_append,
      show v.filter (fun x => decide (permIsRmax p x)) = [] from
        List.filter_eq_nil_iff.mpr (fun x hx => by simp [hv x hx]),List.append_nil]

theorem tail_weight_add (q : Int) (high : Bool) (hs : DecValues (u ++ x :: v))
    (hp : p.Perm (u ++ v)) (he : tailEnd u p ∨ v = []) (hu : s ⊆ u) :
    tailWeight q high s (p ++ [x]) = tailRate q high * tailWeight q high s p := by
  have hn := (tail_perm_iff.mpr hp).nodup_iff.mpr hs.nd
  have hlt := (tail_less hs).1
  have hy : ∀ y ∈ p, permIsRmax p y → x < y := by
    intro y hm h
    rcases he with he | rfl
    · obtain ⟨z,hz,hzy⟩ := tail_bound he h
      exact (hlt _ hz).trans_le hzy
    · exact hlt _ (by simpa using hp.subset hm)
  cases high
  · have ha : permRmaxAbove p [x] = permRmax p := by
      apply congrArg List.length
      apply List.filter_congr
      intro y h
      simp only [decide_eq_decide]
      exact and_iff_left_of_imp (fun hh z hz => by
        rw [List.mem_singleton.mp hz]; exact hy y h hh)
    have h1 : permRmax [x] = 1 := by
      have hh : permIsRmax [x] x := ⟨[],[],rfl,by simp⟩
      simp [permRmax,hh]
    simp [tailWeight,tailRate,permRmax_join hn,ha,h1,pow_succ,Int.mul_comm]
  · have hfull : permHigh s (p ++ [x]) = permHigh s p := by
      apply congrArg List.length
      apply List.filter_congr
      intro y h
      have hmem : y ∈ p := hp.symm.subset (List.mem_append_left _ (hu h))
      simp [permRmax_left hn hmem,hlt _ (hu h)]
    simp [tailWeight,tailRate,hfull]

theorem tail_snoc_sum (q : Int) (high : Bool) (hs : DecValues (u ++ x :: v))
    (hv : v ≠ []) (hu : u.length = w.length) (hc : T ∉ c) (ht : t ≠ T)
    (hsub : s ⊆ u) :
    (∑ p ∈ tailSet (u ++ x :: v) (w ++ t :: c) [x], tailWeight q high s p) =
    if t = D then tailRate q high *
      ∑ p ∈ tailSet (u ++ v) (w ++ c) u, tailWeight q high s p else 0 := by
  split
  · rename_i hd
    rw [Finset.mul_sum,eq_comm]
    refine Finset.sum_bij (fun p _ => p ++ [x]) ?_ ?_ ?_ ?_
    · intro p hp
      exact mem_tailSet.mpr ⟨(tail_snoc hs hv hu hc ht).mpr ⟨hp,hd⟩,
        tailEnd_snoc.mpr (by simp)⟩
    · intro p _ p' _ h
      exact List.append_cancel_right h
    · intro p hp
      obtain ⟨hp,l,y,rfl,hy⟩ := mem_tailSet.mp hp
      rw [List.mem_singleton.mp hy] at hp ⊢
      exact ⟨l,((tail_snoc hs hv hu hc ht).mp hp).1,rfl⟩
    · intro p hp
      obtain ⟨hp,h⟩ := mem_tailSet.mp hp
      exact (tail_weight_add q high hs (mem_permSet.mp hp).1 (.inl h) hsub).symm
  · rename_i hd
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hp,l,y,rfl,hy⟩ := mem_tailSet.mp hp
    rw [List.mem_singleton.mp hy] at hp
    exact False.elim (hd ((tail_snoc hs hv hu hc ht).mp hp).2)


end
end LinFu
