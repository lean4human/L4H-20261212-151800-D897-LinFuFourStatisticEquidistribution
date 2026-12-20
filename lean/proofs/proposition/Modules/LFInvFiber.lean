import LFInvSum
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LinFu

open Finset Letter

def invGrow (e m : List ℕ) := 0 :: invFill e m

theorem invGrow_proj {e m : List ℕ} {l : Letter} (hm : m ∈ invMasks (invZeros e) l) :
    (invGrow e m).tail.map Nat.pred = e ∧ lowBits (invGrow e m).tail = m := by
  have h := ((mem_invMasks ..).mp hm).1
  exact invFill_proj e m h.1 h.2.1

theorem invWord_growth (x : List ℕ) (hp : InvOK (x.map Nat.pred)) (hn : x ≠ [])
    (w : Word) (a : Letter) :
    invWord (0::x) = (w ++ [a]) ++ [.M] ↔
      invWord (x.map Nat.pred) = w ++ [.M] ∧ maskLetter (lowBits x) = a := by
  obtain ⟨z,hz⟩ := invOK_start hp (by simpa)
  have h : ∃ v, invWord (x.map Nat.pred) = v ++ [.M] := by
    rw [hz, invWord_start]
    exact ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := h
  rw [(invWord_peel x hz v).mpr hv, hv]
  have hs : v ++ [maskLetter (lowBits x), Letter.M] =
      (v ++ [maskLetter (lowBits x)]) ++ [.M] := by rw [List.append_assoc]; rfl
  rw [hs, List.append_cancel_right_eq, List.append_cancel_right_eq]
  constructor
  · intro eq
    have hh := congrArg List.reverse eq
    simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
      List.cons.injEq] at hh
    exact ⟨List.reverse_inj.mp hh.2,hh.1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def invNext (E : Finset (List ℕ)) (a : Letter) : Finset (List ℕ) :=
  E.biUnion fun e => (invMasks (invZeros e) a).image (invGrow e)

def invFiber (w : Word) : Finset (List ℕ) := w.foldl invNext {[0]}

theorem invFiber_snoc (w : Word) (a : Letter) :
    invFiber (w ++ [a]) = invNext (invFiber w) a := by
  simp [invFiber]

theorem invFiber_nonempty {e : List ℕ} {w : Word} (h : invWord e = w ++ [.M]) : e ≠ [] := by
  have hlen := congrArg List.length h
  simp at hlen
  intro he
  simp [he] at hlen

theorem mem_invFiber (e : List ℕ) (w : Word) :
    e ∈ invFiber w ↔ InvOK e ∧ invWord e = w ++ [.M] := by
  induction w using List.reverseRecOn generalizing e with
  | nil =>
    change e ∈ ({[0]} : Finset (List ℕ)) ↔ _
    rw [mem_singleton]
    constructor
    · rintro rfl
      constructor
      · simp [InvOK]
      · rfl
    · rintro ⟨ho,hw⟩
      obtain ⟨x,rfl⟩ := invOK_start ho (invFiber_nonempty hw)
      have hlen := congrArg List.length hw
      simp at hlen
      rw [hlen]
  | append_singleton w a ih =>
    rw [invFiber_snoc, invNext, mem_biUnion]
    constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨m,hm,rfl⟩ := mem_image.mp he
      obtain ⟨hp,hl⟩ := (ih z).mp hz
      obtain ⟨hpm,hb⟩ := invGrow_proj hm
      change (invFill z m).map Nat.pred = z at hpm
      change lowBits (invFill z m) = m at hb
      have hn : invFill z m ≠ [] := by
        intro h
        exact invFiber_nonempty hl (by rw [← hpm,h]; rfl)
      have hm' := (mem_invMasks ..).mp hm
      unfold invGrow
      rw [invOK_zero, invWord_growth _ (hpm.symm ▸ hp) hn, hpm, hb]
      exact ⟨⟨hp,hm'.1⟩,hl,hm'.2⟩
    · rintro ⟨ho,hw⟩
      obtain ⟨x,rfl⟩ := invOK_start ho (invFiber_nonempty hw)
      obtain ⟨hp,hm⟩ := (invOK_zero x).mp ho
      have hn : x ≠ [] := by
        have hlen := congrArg List.length hw
        intro h
        simp [h] at hlen
      obtain ⟨hl,ha⟩ := (invWord_growth x hp hn w a).mp hw
      refine ⟨_,(ih _).mpr ⟨hp,hl⟩, mem_image.mpr ⟨lowBits x,
        (mem_invMasks ..).mpr ⟨hm,ha⟩,?_⟩⟩
      rw [invGrow,invFill_cancel]

theorem invGrow_weight (q : ℤ) (f : ℕ → ℤ) {e m : List ℕ} {l : Letter}
    (he : 0 ∈ e) (hm : m ∈ invMasks (invZeros e) l) :
    q ^ invRight (invGrow e m) * f (invZeros (invGrow e m)) =
      q ^ invRight e * maskWeight q f m := by
  obtain ⟨hp,hb⟩ := invGrow_proj hm
  change (invFill e m).map Nat.pred = e at hp
  change lowBits (invFill e m) = m at hb
  have hz : invZeros (invFill e m) = invZeros m := by
    exact (lowBits_size _).2.2.symm.trans (congrArg invZeros hb)
  rw [invGrow, invRight_peel _ (by rw [hp]; exact he), hp, hb, invZeros_zero, hz,
    maskWeight, pow_add, mul_assoc]

theorem sum_invFiber (q : ℤ) (w : Word) (f : ℕ → ℤ) :
    (∑ e ∈ invFiber w, q ^ invRight e * f (invZeros e)) = run q w f := by
  induction w using List.reverseRecOn generalizing f with
  | nil =>
    rw [run_empty]
    have hr : invRight [0] = 1 := by simp [invRight_cons, show invRight [] = 0 by simp [invRight]]
    simp [invFiber,hr,invZeros]
  | append_singleton w a ih =>
    rw [run_snoc, ← ih, invFiber_snoc, invNext, sum_biUnion]
    · refine sum_congr rfl ?_
      intro e he
      have hz : 0 ∈ e := by
        obtain ⟨ho,hw⟩ := (mem_invFiber ..).mp he
        obtain ⟨x,hx⟩ := invOK_start ho (invFiber_nonempty hw)
        simp [hx]
      rw [sum_image, ← sum_invMasks, Finset.mul_sum]
      · exact sum_congr rfl (fun _ hm => invGrow_weight q f hz hm)
      · intro m hm n hn h
        exact (invGrow_proj hm).2.symm.trans
          ((congrArg (fun e => lowBits e.tail) h).trans (invGrow_proj hn).2)
    · intro e _ z _ h
      refine disjoint_left.mpr ?_
      intro t ht hu
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      obtain ⟨n,hn,hg⟩ := mem_image.mp hu
      exact h ((invGrow_proj hm).1.symm.trans
        ((congrArg (fun e => e.tail.map Nat.pred) hg.symm).trans (invGrow_proj hn).1))

end LinFu
