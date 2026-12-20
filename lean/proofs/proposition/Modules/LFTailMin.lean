import LFTailExpand
namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {p u s : List Nat} {x : Nat} {w : Word}

theorem tail_min_snoc (hs : DecValues (u ++ [x])) (hu : u.length = w.length) :
    p ++ [x] ∈ permSet (u ++ [x]) (w ++ [M]) ↔ p ∈ permSet u w := by
  rw [mem_permSet,mem_permSet,tail_perm_iff,List.append_nil]
  constructor
  · rintro ⟨hp,ha,hw⟩
    have hp' : p.Perm (u ++ []) := by simpa using hp
    have hn := (tail_perm_iff.mpr hp').nodup_iff.mpr hs.nd
    rw [tail_map hn hp'] at hw
    exact ⟨hp,permAvoid_left ha,(List.append_inj hw (by simp [hu])).1⟩
  · rintro ⟨hp,ha,hw⟩
    have hp' : p.Perm (u ++ []) := by simpa using hp
    have hn := (tail_perm_iff.mpr hp').nodup_iff.mpr hs.nd
    have hm : ∀ y ∈ p, x < y := fun y hy => (tail_less hs).1 y (hp.subset hy)
    refine ⟨hp,(permAvoid_split hm (by simp)).mpr ⟨ha,?_,?_⟩,?_⟩
    · intro a b c d i j k l h
      simp at h
    · intro y _ _ z hz
      simp at hz
    · rw [tail_map hn hp',permLetter_min hn hm,hw]
      rfl

theorem tail_min_sum (q : Int) (high : Bool) (hs : DecValues (u ++ [x]))
    (hu : u.length = w.length) (hsub : s ⊆ u) :
    (∑ p ∈ tailSet (u ++ [x]) (w ++ [M]) [x], tailWeight q high s p) =
    tailRate q high * ∑ p ∈ permSet u w, tailWeight q high s p := by
  rw [Finset.mul_sum,eq_comm]
  refine Finset.sum_bij (fun p _ => p ++ [x]) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_tailSet.mpr ⟨(tail_min_snoc hs hu).mpr hp,tailEnd_snoc.mpr (by simp)⟩
  · intro p _ p' _ h
    exact List.append_cancel_right h
  · intro p hp
    obtain ⟨hp,l,y,rfl,hy⟩ := mem_tailSet.mp hp
    rw [List.mem_singleton.mp hy] at hp ⊢
    exact ⟨l,(tail_min_snoc hs hu).mp hp,rfl⟩
  · intro p hp
    have hp' : p.Perm (u ++ []) := by simpa using (mem_permSet.mp hp).1
    exact (tail_weight_add q high hs hp' (.inr rfl) hsub).symm

theorem tail_full_set (u : List Nat) (x : Nat) (w : Word) :
    permSet (u ++ [x]) w = tailSet (u ++ [x]) w (u ++ [x]) := by
  ext p
  rw [mem_tailSet]
  refine (and_iff_left_of_imp ?_).symm
  intro hp
  have hm := (mem_permSet.mp hp).1
  cases p using List.reverseRecOn with
  | nil =>
    have h := hm.length_eq
    simp at h
  | append_singleton p y => exact tailEnd_snoc.mpr (hm.subset (by simp))

def tailFull (q : Int) (high : Bool) (a b : Word) :=
  if high then pG q a b else pB q (a ++ b)

theorem tailFull_eq (q : Int) (high : Bool) (a b : Word)
    (hs : DecValues s) (hl : s.length = (a ++ b).length) :
    tailFull q high a b = ∑ p ∈ permSet s (a ++ b), tailWeight q high (s.take a.length) p := by
  cases high
  · exact pB_eq q (a ++ b) hs hl
  · exact pG_eq q a b hs hl

theorem tail_min_diff (q : Int) (high : Bool) (a b : Word) :
    tailFull q high a (b ++ [M]) - tailRate q high * tailFull q high a b =
    tailF q high a b [M] := by
  obtain ⟨u,v,x,hs,hu,hv⟩ := tail_decomp (a ++ b).length 0
  have hv' := List.length_eq_zero_iff.mp hv
  subst v
  have hs' : DecValues u := (List.pairwise_append.mp hs).1
  have hx : x ∉ u := fun h => Nat.lt_irrefl _ ((tail_less hs).1 _ h)
  have hle : a.length ≤ u.length := by simp [hu]
  rw [tailFull_eq q high a (b ++ [M]) hs (by simp [hu,Nat.add_assoc]),
    tailFull_eq q high a b hs' hu,tailF_eq q high a b [M] u [x] hs hu rfl,
    ← List.append_assoc a b, List.take_append_of_le_length hle,
    tail_full_set u x,tail_partition _ _ _ hx,
    tail_min_sum q high hs hu (fun _ h => List.mem_of_mem_take h)]
  omega

end
end LinFu
