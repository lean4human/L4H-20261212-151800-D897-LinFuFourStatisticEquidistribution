import LFTailWeight
namespace LinFu
open Letter
open scoped Classical
noncomputable section

theorem tail_decomp (i j : Nat) :
    ∃ u v : List Nat, ∃ x : Nat,
      DecValues (u ++ x :: v) ∧ u.length = i ∧ v.length = j := by
  let s := permRange (i+j+1)
  have h : s.length = i+j+1 := by simp [s,permRange]
  have hi : i < s.length := by omega
  have he := List.take_append_drop i s
  have hl : (s.take i).length = i := by simp [Nat.le_of_lt hi]
  cases hdrop : s.drop i with
  | nil =>
    rw [hdrop,List.append_nil] at he
    have hn := congrArg List.length he
    omega
  | cons x v =>
    rw [hdrop] at he
    have he' := congrArg List.length he
    simp only [List.length_append,List.length_cons] at he'
    exact ⟨s.take i,v,x,by rw [he]; exact decRange _, hl, by omega⟩

theorem tail_step (q : Int) (high : Bool) (a b c : Word) (t : Letter)
    (hc : c ≠ []) (hct : T ∉ c) (ht : t ≠ T) :
    tailF q high a (b ++ [t]) c =
      tailF q high a b (t :: c) +
      if t = D then tailRate q high * tailF q high a b c else 0 := by
  obtain ⟨u,v,x,hs,hu,hv⟩ := tail_decomp (a ++ b).length c.length
  have hv' : v ≠ [] := by
    intro h
    exact hc (List.length_eq_zero_iff.mp (by simp [← hv,h]))
  have hs' : DecValues ((u ++ [x]) ++ v) := by simpa using hs
  have hdec : DecValues (u ++ v) := by
    obtain ⟨hu',hxv,hcross⟩ := List.pairwise_append.mp hs
    exact List.pairwise_append.mpr ⟨hu',(List.pairwise_cons.mp hxv).2,
      fun y hy z hz => hcross y hy z (by simp [hz])⟩
  have hx : x ∉ u := fun h => Nat.lt_irrefl _ ((tail_less hs).1 _ h)
  have hle : a.length ≤ u.length := by simp [hu]
  rw [tailF_eq q high a (b ++ [t]) c (u ++ [x]) v hs' (by simp [hu,Nat.add_assoc]) hv,
    tailF_eq q high a b (t :: c) u (x :: v) hs hu (by simp [hv]),
    tailF_eq q high a b c u v hdec hu hv,
    List.take_append_of_le_length hle, List.append_assoc u,
    ← List.append_assoc a b, List.append_assoc (a ++ b),List.singleton_append,List.singleton_append]
  rw [tail_partition _ _ _ hx,
    tail_snoc_sum q high hs hv' hu hct ht (fun _ h => List.mem_of_mem_take h)]

theorem tail_core (q : Int) (high : Bool) (a c : Word) :
    tailF q high a [] c = tailF q false a [] c := by
  obtain ⟨u,v,x,hs,hu,hv⟩ := tail_decomp a.length c.length
  have hdec : DecValues (u ++ v) := by
    obtain ⟨hu',hxv,hcross⟩ := List.pairwise_append.mp hs
    exact List.pairwise_append.mpr ⟨hu',(List.pairwise_cons.mp hxv).2,
      fun y hy z hz => hcross y hy z (by simp [hz])⟩
  have hu' : u.length = (a ++ []).length := by simpa using hu
  rw [tailF_eq q high a [] c u v hdec hu' hv,tailF_eq q false a [] c u v hdec hu' hv,
    ← hu,List.take_length]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hm,he⟩ := mem_tailSet.mp hp
  simp [tailWeight,tail_high_all (mem_permSet.mp hm).1 he hdec]

theorem tail_expand (q : Int) (high : Bool) (a b c : Word)
    (hb : T ∉ b) (hc : c ≠ []) (ht : T ∉ c) :
    tailF q high a b c =
      delSum (tailRate q high) b (fun v => tailF q false a [] (v ++ c)) := by
  induction b using List.reverseRecOn generalizing c with
  | nil => exact tail_core q high a c
  | append_singleton b t ih =>
    have hb' : T ∉ b := fun h => hb (by simp [h])
    have ht' : t ≠ T := fun h => hb (by simp [h])
    have ht'' : T ∉ t :: c := by simp [Ne.symm ht',ht]
    rw [tail_step q high a b c t hc ht ht',delSum_append,
      ih (t :: c) hb' (by simp) ht'']
    cases t with
    | T => contradiction
    | M => simp only [delSum, List.append_assoc, List.singleton_append,
        reduceCtorEq,ite_false,Int.add_zero]
    | D =>
      simp only [delSum, List.append_assoc, List.singleton_append,List.append_nil,ite_true]
      rw [delSum_add,delSum_mul,ih c hb' hc ht]

end
end LinFu
