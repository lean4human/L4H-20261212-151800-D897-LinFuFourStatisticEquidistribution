import LFBridge
import LFInv

namespace LinFu
open scoped Classical
variable {n : ℕ}

noncomputable def frozenRight (f : Fin n → Fin n) :=
  Nat.card {i : Fin n // ∀ j : Fin n, i < j → f i < f j}

def frozenInv (f : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, (f i).val ≤ i.val) ∧
    ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ f i = f j ∧ f k < f i

noncomputable def frozenInvStats (f : Fin n → Fin n) :=
  (Nat.card {i : Fin n // (f i).val = 0},
   Nat.card {i : Fin n // (f i).val = i.val},
   frozenRight f,
   n - Nat.card (Set.range f))

theorem invOK_iff_entries (f : Fin n → Fin n) :
    frozenInv f ↔ InvOK (entries f) := by
  constructor
  · rintro ⟨h,ha⟩
    constructor
    · intro i hi
      simpa [entries] using h ⟨i, by simpa using hi⟩
    · intro i j k hi hj hk hij hjk he
      let a : Fin n := ⟨i, by simpa using hi⟩
      let b : Fin n := ⟨j, by simpa using hj⟩
      let c : Fin n := ⟨k, by simpa using hk⟩
      have hab : f a = f b := Fin.ext (by simpa [entries, a, b] using he)
      have hle : (f a).val ≤ (f c).val := Nat.le_of_not_gt fun ht =>
        ha ⟨a,b,c,hij,hjk,hab,ht⟩
      simpa [a,c,entries] using hle
  · rintro ⟨h,ha⟩
    constructor
    · intro i
      simpa only [entries_val] using h i.val (by simp)
    · rintro ⟨i,j,k,hij,hjk,he,hlt⟩
      have hle := ha i.val j.val k.val (by simp) (by simp) (by simp) hij hjk
        (by simp only [entries_val, he])
      simp only [entries_val] at hle
      exact (Nat.not_lt_of_le hle) hlt

theorem inv_entries_exists (p : List ℕ) (hl : p.length = n) (ho : InvOK p) :
    ∃ f : Fin n → Fin n, entries f = p := by
  apply exists_entries p hl
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  exact (ho.1 i hi).trans_lt (hi.trans_eq hl)

theorem inv_entries_zero (f : Fin n → Fin n) :
    Nat.card {i : Fin n // (f i).val = 0} = invZeros (entries f) := by
  rw [invZeros, List.count_eq_countP, List.countP_eq_length_filter]
  apply entries_filter
  simp

theorem inv_entries_max (f : Fin n → Fin n) :
    Nat.card {i : Fin n // (f i).val = i.val} = (invWord (entries f)).count .M := by
  rw [invWord, entries_length]
  apply entries_letters
  intro i
  by_cases h : (f i).val = i.val
  · have hi : i.val ∈ entries f := (entries_mem _ _).mpr ⟨i,h⟩
    simp [invLetter, hi, h]
  · by_cases hi : i.val ∈ entries f <;> simp [invLetter, hi, h]

theorem inv_entries_right (f : Fin n → Fin n) :
    frozenRight f = invRight (entries f) := by
  rw [frozenRight, invRight_eq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  let e := (Fin.castOrderIso (entries_length f).symm).toEquiv
  apply Equiv.subtypeEquiv e
  intro i
  constructor
  · intro h j hj
    have h' : (f i).val < (f (e.symm j)).val := h _ hj
    simp only [entries, List.getElem_ofFn] at *
    exact h'
  · intro h j hj
    have h' := h (e j) hj
    change (f i).val < (f j).val
    simp only [entries, List.getElem_ofFn] at *
    exact h'

theorem inv_entries_missing (f : Fin n → Fin n) :
    n - Nat.card (Set.range f) = (invWord (entries f)).count .T := by
  have hc : n - Nat.card (Set.range f) =
      Nat.card {i : Fin n // i ∉ Set.range f} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_fin]
  rw [hc, invWord, entries_length]
  apply entries_letters
  intro i
  have hi : i.val ∈ entries f ↔ i ∈ Set.range f := by
    rw [entries_mem]
    exact exists_congr (fun _ => Fin.ext_iff.symm)
  by_cases h : i ∈ Set.range f
  · simp only [invLetter, (hi.mpr h), not_true_eq_false, ite_false]
    split <;> simp [h]
  · simp [invLetter, hi, h]

theorem inv_entries_card (n a b c d : ℕ) :
    Nat.card {f : Fin n → Fin n // frozenInv f ∧ frozenInvStats f = (a,b,c,d)} =
    Nat.card {p : List ℕ // p.length = n ∧ InvOK p ∧ invZeros p = a ∧
      (invWord p).count .M = b ∧ invRight p = c ∧ (invWord p).count .T = d} := by
  apply Nat.card_congr
  apply entries_equiv id _ _ Function.injective_id
  · intro f
    simp only [id_eq, entries_length, true_and, invOK_iff_entries, frozenInvStats,
      Prod.mk.injEq, inv_entries_zero, inv_entries_max, inv_entries_right, inv_entries_missing]
  · intro p h
    exact inv_entries_exists p h.1 h.2.1

end LinFu
