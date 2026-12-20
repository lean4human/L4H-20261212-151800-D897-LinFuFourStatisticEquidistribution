import LFInvPeel

namespace LinFu

theorem invRight_cons (a : ℕ) (l : List ℕ) :
    invRight (a::l) = (if ∀ y ∈ l, a < y then 1 else 0) + invRight l := by
  have ha : (∀ j : Fin (l.length + 1), (0 : Fin (l.length + 1)) < j →
      (a::l)[0] < (a::l)[j.val]) ↔ ∀ y ∈ l, a < y := by
    constructor
    · intro h y hy
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
      exact h (Fin.succ ⟨j,hj⟩) (Fin.succ_pos _)
    · intro h j
      refine Fin.cases ?_ (fun i _ => ?_) j
      · simp
      · exact h _ (List.getElem_mem i.isLt)
  have hb (i : Fin l.length) :
      (∀ j : Fin (l.length + 1), i.succ < j → (a::l)[i.succ.val] < (a::l)[j.val]) ↔
      ∀ j : Fin l.length, i < j → l[i.val] < l[j.val] := by
    constructor
    · intro h j hlt
      exact h j.succ (Fin.succ_lt_succ_iff.mpr hlt)
    · intro h j
      refine Fin.cases ?_ (fun k hlt => ?_) j
      · simp
      · exact h k (Fin.succ_lt_succ_iff.mp hlt)
  unfold invRight
  rw [Finset.card_filter, Finset.card_filter]
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  congr 1
  · split <;> split
    · rfl
    · rename_i h hn
      exact False.elim (hn (ha.mp h))
    · rename_i hn h
      exact False.elim (hn (ha.mpr h))
    · rfl
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hb]

def maskBonus (m : List ℕ) : ℕ := if m.getLast? = some 1 then 1 else 0

theorem invRight_skip (a : ℕ) (l : List ℕ) :
    invRight (0::a::l) = invRight (0::l) +
      (if 0 < a ∧ ∀ y ∈ l, a < y then 1 else 0) := by
  rw [invRight_cons, invRight_cons a, invRight_cons 0]
  simp only [List.forall_mem_cons]
  cases a with
  | zero => simp
  | succ a =>
    simp only [Nat.zero_lt_succ, true_and]
    omega

theorem maskBonus_cons (a : ℕ) (m : List ℕ) :
    maskBonus (a::m) = maskBonus m + (if a = 1 ∧ m = [] then 1 else 0) := by
  cases m with
  | nil => simp [maskBonus]
  | cons b m => simp [maskBonus, List.getLast?_cons_cons]

theorem lowBits_nil (x : List ℕ) : lowBits x = [] ↔ ∀ y ∈ x, 1 < y := by
  induction x with
  | nil => simp [lowBits]
  | cons a l ih =>
    match a with
    | 0 | 1 | _+2 => simp [lowBits, ih]

theorem invRight_core (x : List ℕ) :
    invRight (0::x) = invRight (0::x.map Nat.pred) + maskBonus (lowBits x) := by
  induction x with
  | nil => simp [lowBits, maskBonus]
  | cons a l ih =>
    rw [invRight_skip, List.map_cons, invRight_skip, ih]
    match a with
    | 0 => simp [lowBits, maskBonus_cons]
    | 1 =>
      simp [lowBits, maskBonus_cons, lowBits_nil, Nat.add_assoc]
    | a+2 =>
      have hh : (∀ y ∈ l, a+2 < y) ↔ ∀ y ∈ l.map Nat.pred, (a+2).pred < y := by
        simp only [List.forall_mem_map, Nat.pred_eq_sub_one]
        constructor <;> intro h y hy <;> specialize h y hy <;> omega
      simp only [lowBits, hh, Nat.pred_succ, Nat.zero_lt_succ, true_and]
      omega

theorem invRight_peel (x : List ℕ) (hz : 0 ∈ x.map Nat.pred) :
    invRight (0::x) = invRight (x.map Nat.pred) + maskBonus (lowBits x) := by
  rw [invRight_core, invRight_cons]
  have h : ¬ ∀ y ∈ x.map Nat.pred, 0 < y := fun t => Nat.lt_irrefl 0 (t 0 hz)
  rw [ite_eq_right h, Nat.zero_add]

end LinFu
