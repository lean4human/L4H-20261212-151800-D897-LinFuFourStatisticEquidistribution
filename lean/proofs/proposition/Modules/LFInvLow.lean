import LFWord

namespace LinFu

def No110 (x : List Nat) : Prop :=
  ∀ i j k (hi : i < x.length) (hj : j < x.length) (hk : k < x.length),
    i < j → j < k → x[i] = x[j] → x[i] ≤ x[k]

def SafeAfter (a : Nat) (x : List Nat) : Prop :=
  ∀ i j (hi : i < x.length) (hj : j < x.length), i < j → x[i] = a → a ≤ x[j]

theorem no110_cons (a : Nat) (x : List Nat) :
    No110 (a :: x) ↔ No110 x ∧ SafeAfter a x := by
  constructor
  · intro h
    constructor
    · intro i j k hi hj hk hij hjk
      exact h (i+1) (j+1) (k+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hjk)
    · intro i j hi hj hij he
      exact h 0 (i+1) (j+1) (Nat.zero_lt_succ _)
        (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _)
        (Nat.succ_lt_succ hij) he.symm
  · rintro ⟨hx, ha⟩ i j k hi hj hk hij hjk he
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          exact ha j k (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk)
            (Nat.lt_of_succ_lt_succ hjk) he.symm
        | succ i =>
          exact hx i j k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hij)
            (Nat.lt_of_succ_lt_succ hjk) he

@[simp] theorem no110_zero (x : List Nat) : No110 (0 :: x) ↔ No110 x := by
  rw [no110_cons]
  exact ⟨And.left, fun h => ⟨h,fun _ _ _ _ _ _ => Nat.zero_le _⟩⟩

def lowBits : List Nat → List Nat
  | [] => []
  | 0 :: l => 0 :: lowBits l
  | 1 :: l => 1 :: lowBits l
  | (_+2) :: l => lowBits l

theorem safe_cons (a b : Nat) (l : List Nat) :
    SafeAfter a (b :: l) ↔ SafeAfter a l ∧ (b = a → ∀ y ∈ l, a ≤ y) := by
  constructor
  · intro h
    constructor
    · intro i j hi hj hij
      exact h (i+1) (j+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (Nat.succ_lt_succ hij)
    · intro e y hy
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
      exact h 0 (j+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj)
        (Nat.zero_lt_succ _) e
  · rintro ⟨hs,hb⟩ i j hi hj hij he
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact hb he _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
      | succ i =>
        exact hs i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij) he

theorem safe_big (a : Nat) (x : List Nat) :
    SafeAfter (a+2) x ↔ SafeAfter (a+1) (x.map Nat.pred) := by
  induction x with
  | nil => simp [SafeAfter]
  | cons b l ih =>
    rw [List.map_cons, safe_cons, safe_cons, ih]
    have hb : b = a+2 ↔ b.pred = a+1 := by rw [Nat.pred_eq_sub_one]; omega
    have hh : (∀ y ∈ l, a+2 ≤ y) ↔ ∀ y ∈ l.map Nat.pred, a+1 ≤ y := by
      simp only [List.forall_mem_map]
      simp only [Nat.pred_eq_sub_one]
      constructor <;> intro h y hy <;> specialize h y hy <;> omega
    rw [hb, hh]

@[simp] theorem zero_lowBits (x : List Nat) : 0 ∈ lowBits x ↔ 0 ∈ x := by
  induction x with
  | nil => simp [lowBits]
  | cons a l ih =>
    match a with
    | 0 | 1 | _+2 => simp [lowBits, ih]

theorem safe_one (x : List Nat) : SafeAfter 1 x ↔ SafeAfter 1 (lowBits x) := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    have hn (z : List Nat) : (∀ y ∈ z, 1 ≤ y) ↔ 0 ∉ z :=
      ⟨fun h h0 => Nat.not_succ_le_zero _ (h 0 h0), fun h y hy => by
        have ne : y ≠ 0 := by intro e; exact h (e ▸ hy)
        omega⟩
    match a with
    | 0 | 1 | _+2 => simp [lowBits, safe_cons, hn, ih]

theorem no110_split (l : List Nat) :
    No110 l ↔ No110 (l.map Nat.pred) ∧ No110 (lowBits l) := by
  induction l with
  | nil => simp [No110, lowBits]
  | cons a l ih =>
    match a with
    | 0 => simp [lowBits, ih]
    | 1 =>
      rw [no110_cons, ih, safe_one, lowBits, no110_cons, List.map_cons]
      change _ ↔ No110 (0 :: l.map Nat.pred) ∧ _
      rw [no110_zero, and_assoc]
    | a+2 =>
      rw [no110_cons, ih, safe_big, lowBits, List.map_cons, no110_cons]
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end LinFu
