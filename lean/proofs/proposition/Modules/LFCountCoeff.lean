import LFInvFiber
import LFPermFiber

namespace LinFu

open Finset Letter

private def countTail (q : ℤ) (c i : ℕ) : ℤ :=
  if i < c then 0 else q^(i-c)

private theorem countTail_step (q : ℤ) (c i : ℕ) :
    countTail q c i = (if i = c then 1 else 0) + q * countTail q (c+1) i := by
  rcases Nat.lt_trichotomy i c with h | h | h
  · simp [countTail,h,Nat.ne_of_lt h,show i < c+1 by omega]
  · subst i
    simp [countTail]
  · have he : i-c = i-(c+1)+1 := by omega
    simp [countTail,show ¬i<c by omega,show ¬i<c+1 by omega,show i≠c by omega,he,pow_succ']

private theorem countTail_sum (q : ℤ) (c : ℕ) (S : Finset (List ℕ)) (r : List ℕ → ℕ) :
    (∑ p ∈ S, countTail q c (r p)) =
      ((S.filter fun p => r p = c).card : ℤ) + q * ∑ p ∈ S, countTail q (c+1) (r p) := by
  simp only [countTail_step q c, sum_add_distrib, ← Finset.mul_sum]
  rw [← sum_filter]
  simp

theorem count_coeff (S T : Finset (List ℕ)) (r t : List ℕ → ℕ)
    (hh : ∀ q : ℤ, (∑ p ∈ S, q ^ r p) = ∑ p ∈ T, q ^ t p) (c : ℕ) :
    (S.filter fun p => r p = c).card = (T.filter fun p => t p = c).card := by
  let q : ℤ := S.card + T.card + 1
  have hp : 0 < q := by unfold q; omega
  have peel (i : ℕ) (h :
      (∑ p ∈ S, countTail q i (r p)) = ∑ p ∈ T, countTail q i (t p)) :
      (S.filter fun p => r p = i).card = (T.filter fun p => t p = i).card ∧
      (∑ p ∈ S, countTail q (i+1) (r p)) = ∑ p ∈ T, countTail q (i+1) (t p) := by
    rw [countTail_sum q i S r, countTail_sum q i T t] at h
    have hs : ((S.filter fun p => r p = i).card : ℤ) < q := by
      have := card_filter_le S (fun p => r p = i)
      unfold q
      omega
    have ht : ((T.filter fun p => t p = i).card : ℤ) < q := by
      have := card_filter_le T (fun p => t p = i)
      unfold q
      omega
    have hm := congrArg (fun z => z % q) h
    simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hs,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) ht] at hm
    constructor
    · omega
    · rw [hm] at h
      exact Int.eq_of_mul_eq_mul_left (ne_of_gt hp) (add_left_cancel h)
  apply (peel c ?_).1
  induction c with
  | zero => simpa [countTail] using hh q
  | succ c ih => exact (peel c ih).2

theorem count_word
    (h : ∀ (q : ℤ) (w : Word) (f : ℕ → ℤ), permSum q w f = run q w f)
    (w : Word) (a c : ℕ) :
    ((permFiber w).filter fun p => permRmin p = a ∧ permRmax p = c).card =
    ((invFiber w).filter fun e => invZeros e = a ∧ invRight e = c).card := by
  rw [← filter_filter, ← filter_filter]
  apply count_coeff
  intro q
  have he := (h q w (fun j => if j = a then 1 else 0)).trans
    (sum_invFiber q w _).symm
  simpa only [permSum, mul_ite, mul_one, mul_zero, sum_filter] using he

end LinFu
