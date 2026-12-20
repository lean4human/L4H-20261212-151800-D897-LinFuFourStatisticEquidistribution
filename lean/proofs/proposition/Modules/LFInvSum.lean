import LFInvMask
import LFLinear

namespace LinFu

open Finset Letter

def maskWeight (q : ℤ) (f : ℕ → ℤ) (m : List ℕ) : ℤ :=
  q ^ maskBonus m * f (invZeros m + 1)

theorem maskWeight_zero (q : ℤ) (f : ℕ → ℤ) (m : List ℕ) :
    maskWeight q f (0::m) = maskWeight q (step q T f) m := by
  simp [maskWeight, maskBonus_cons, step]

theorem invMCode_zeros (s i : ℕ) : invZeros (invMCode s i) = i := by
  simp [invMCode, invZeros, List.count_replicate]

theorem invMCode_bonus (s i : ℕ) (hi : i < s) : maskBonus (invMCode s i) = 1 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show s-i ≠ 0 by omega)
  rw [invMCode, hn, List.replicate_succ', ← List.append_assoc, ← List.cons_append]
  simp only [maskBonus, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    ↓reduceIte]

theorem sum_invMSet (q : ℤ) (f : ℕ → ℤ) (s : ℕ) :
    (∑ m ∈ invMSet s, maskWeight q f m) = step q M f (s+1) := by
  unfold invMSet
  rw [sum_image]
  · rw [sum_range_succ]
    have hs : (∑ i ∈ range s, maskWeight q f (invMCode s i)) =
        q * (∑ i ∈ range s, f (i+1)) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun i hi => by
        rw [maskWeight, invMCode_zeros, invMCode_bonus s i (mem_range.mp hi), pow_one])
    rw [hs, maskWeight, invMCode_zeros]
    cases s with
    | zero => simp [step, maskBonus, invMCode]
    | succ s =>
      have h : maskBonus (invMCode (s+1) (s+1)) = 0 := by
        rw [invMCode, Nat.sub_self, List.replicate_zero, List.append_nil,
          List.replicate_succ', ← List.cons_append]
        simp only [maskBonus, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq, Nat.zero_ne_one, ↓reduceIte]
      rw [h, pow_zero, one_mul, add_comm]
      rfl
  · intro i _ j _ hij
    simpa only [invMCode_zeros] using congrArg invZeros hij

theorem sum_invDSet (q : ℤ) (f : ℕ → ℤ) (s : ℕ) :
    (∑ m ∈ invDSet s, maskWeight q f m) = step q D f s := by
  induction s generalizing f with
  | zero => simp [invDSet, step]
  | succ s ih =>
    cases s with
    | zero => simp [invDSet, step]
    | succ s =>
      have hd : Disjoint (invMSet s) (invDSet (s+1)) := by
        refine disjoint_left.mpr ?_
        intro m hm hu
        have := ((invMasks_M s m).mp hm).2.symm.trans ((invMasks_D _ m).mp hu).2
        contradiction
      rw [invDSet, sum_image, sum_union hd]
      · simp only [maskWeight_zero, sum_invMSet, ih]
        rw [add_comm]
        exact (step_TD q f (s+1) (Nat.zero_lt_succ _)).symm
      · exact fun _ _ _ _ h => (List.cons.inj h).2

theorem sum_invMasks (q : ℤ) (f : ℕ → ℤ) (s : ℕ) (l : Letter) :
    (∑ m ∈ invMasks s l, maskWeight q f m) = step q l f s := by
  cases l with
  | D => exact sum_invDSet q f s
  | M =>
    cases s with
    | zero => simp [invMasks, step]
    | succ s => exact sum_invMSet q f s
  | T =>
    cases s with
    | zero => simp [invMasks, maskWeight, maskBonus, invZeros, step]
    | succ s =>
      have hz : invZeros (List.replicate (s+1) 0) = s+1 := by simp [invZeros]
      have hb : maskBonus (List.replicate (s+1) 0) = 0 := by
        simp [maskBonus, List.replicate_succ']
      rw [invMasks, sum_singleton, maskWeight, hz, hb, pow_zero, one_mul]
      rfl

end LinFu
