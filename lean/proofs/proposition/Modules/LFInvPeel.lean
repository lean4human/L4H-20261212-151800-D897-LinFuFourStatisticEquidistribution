import LFInv
import LFInvLow

namespace LinFu

def maskOK (s : ℕ) (m : List ℕ) : Prop :=
  m.length = s ∧ (∀ y ∈ m, y ≤ 1) ∧ No110 m

def maskLetter (m : List ℕ) : Letter :=
  if 1 ∉ m then .T else if m.head? = some 1 then .M else .D

def invFill : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | 0 :: l, m => m.headD 0 :: invFill l m.tail
  | (a+1) :: l, m => (a+2) :: invFill l m

@[simp] theorem invZeros_zero (l : List ℕ) : invZeros (0::l) = invZeros l + 1 := by
  simp [invZeros]

@[simp] theorem invZeros_pos (a : ℕ) (l : List ℕ) : invZeros ((a+1)::l) = invZeros l := by
  simp [invZeros]

theorem invFill_cancel (x : List ℕ) : invFill (x.map Nat.pred) (lowBits x) = x := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    match a with
    | 0 | 1 | _+2 => simp [lowBits, invFill, ih]

theorem invFill_proj (e m : List ℕ) (hs : m.length = invZeros e) (hb : ∀ y ∈ m, y ≤ 1) :
    (invFill e m).map Nat.pred = e ∧ lowBits (invFill e m) = m := by
  induction e generalizing m with
  | nil =>
    have : m = [] := List.eq_nil_of_length_eq_zero hs
    subst m
    exact ⟨rfl, rfl⟩
  | cons a l ih =>
    cases a with
    | zero =>
      rw [invZeros_zero] at hs
      cases m with
      | nil => simp at hs
      | cons b m =>
        obtain ⟨h1,h2⟩ := ih m (Nat.succ.inj hs)
          (fun y hy => hb y (List.mem_cons_of_mem _ hy))
        have hb' := hb b (List.mem_cons_self ..)
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> simp [invFill, lowBits, h1, h2]
    | succ a =>
      obtain ⟨h1,h2⟩ := ih m (by simpa using hs) hb
      simp [invFill, lowBits, h1, h2]

theorem lowBits_size (x : List ℕ) :
    (lowBits x).length = invZeros (x.map Nat.pred) ∧
    (∀ y ∈ lowBits x, y ≤ 1) ∧ invZeros (lowBits x) = invZeros x := by
  induction x with
  | nil => simp [lowBits, invZeros]
  | cons a l ih =>
    match a with
    | 0 | 1 | _+2 => simp [lowBits, ih.1, ih.2.2]; exact ih.2.1

theorem invOK_zero (x : List ℕ) :
    InvOK (0 :: x) ↔ InvOK (x.map Nat.pred) ∧ maskOK (invZeros (x.map Nat.pred)) (lowBits x) := by
  have hbound : (∀ i (hi : i < (0::x).length), (0::x)[i] ≤ i) ↔
      (∀ i (hi : i < (x.map Nat.pred).length), (x.map Nat.pred)[i] ≤ i) := by
    constructor
    · intro h i hi
      rw [List.getElem_map, Nat.pred_eq_sub_one]
      have hh := h (i+1) (Nat.succ_lt_succ (by simpa using hi))
      rw [List.getElem_cons_succ] at hh
      omega
    · intro h i hi
      cases i with
      | zero => exact le_rfl
      | succ i =>
        have hh := h i (by simpa using Nat.lt_of_succ_lt_succ hi)
        rw [List.getElem_map, Nat.pred_eq_sub_one] at hh
        rw [List.getElem_cons_succ]
        omega
  change (_ ∧ No110 (0::x)) ↔ (_ ∧ No110 (x.map Nat.pred)) ∧ _
  rw [hbound, no110_zero, no110_split, and_assoc]
  simp only [maskOK, (lowBits_size x).1, true_and]
  rw [and_iff_right (lowBits_size x).2.1]

theorem invOK_start {x : List ℕ} (ho : InvOK x) (hn : x ≠ []) : ∃ y, x = 0::y := by
  cases x with
  | nil => contradiction
  | cons a x =>
    have h : a ≤ 0 := ho.1 0 (Nat.zero_lt_succ _)
    exact ⟨x, by rw [Nat.eq_zero_of_le_zero h]⟩

@[simp] theorem invWord_length (e : List ℕ) : (invWord e).length = e.length := by
  simp [invWord]

theorem invWord_start (z : List ℕ) :
    invWord (0 :: z) = (List.range z.length).reverse.map
        (fun i => invLetter (0 :: z) (i+1)) ++ [.M] := by
  have h0 : invLetter (0::z) 0 = .M := by simp [invLetter]
  simp [invWord, List.range_succ_eq_map, List.map_reverse, Function.comp_def, h0]

theorem invLetter_shift (x : List ℕ) (i : ℕ) :
    invLetter (0 :: x) (i+2) = invLetter (x.map Nat.pred) (i+1) := by
  have h1 : i+2 ∈ 0::x ↔ i+1 ∈ x.map Nat.pred := by
    simp only [List.mem_cons, List.mem_map]
    constructor
    · rintro (h|h)
      · omega
      · exact ⟨i+2,h,rfl⟩
    · rintro ⟨j,h,e⟩
      rw [Nat.pred_eq_sub_one] at e
      have : j = i+2 := by omega
      exact .inr (this ▸ h)
  have h2 : (0 :: x)[i+2]? = some (i+2) ↔ (x.map Nat.pred)[i+1]? = some (i+1) := by
    rw [List.getElem?_cons_succ, List.getElem?_map]
    cases x[i+1]? with
    | none => simp
    | some a =>
      simp only [Option.map_some, Option.some.injEq, Nat.pred_eq_sub_one]
      omega
  simp only [invLetter, h1, h2]

@[simp] theorem one_lowBits (x : List ℕ) : 1 ∈ lowBits x ↔ 1 ∈ x := by
  induction x with
  | nil => simp [lowBits]
  | cons a l ih =>
    match a with
    | 0 | 1 | _+2 => simp [lowBits, ih]

theorem invWord_peel (x : List ℕ) {z : List ℕ}
    (hp : x.map Nat.pred = 0 :: z) (w : Word) :
    invWord (0 :: x) = w ++ [maskLetter (lowBits x),.M] ↔
    invWord (x.map Nat.pred) = w ++ [.M] := by
  have hx : x.length = z.length + 1 := by simpa using congrArg List.length hp
  have hm : invLetter (0::x) 1 = maskLetter (lowBits x) := by
    cases x with
    | nil => simp at hp
    | cons a x =>
      have h : a.pred = 0 := (List.cons.inj hp).1
      rw [Nat.pred_eq_sub_one] at h
      have : a=0 ∨ a=1 := by omega
      rcases this with rfl|rfl <;> simp [invLetter, maskLetter, lowBits]
  have hs (i : ℕ) : invLetter (0 :: x) (i+2) = invLetter (0::z) (i+1) := by
    rw [invLetter_shift, hp]
  rw [invWord_start, hp, invWord_start, hx, List.range_succ_eq_map]
  simp [List.map_reverse, Function.comp_def, hm, hs]

end LinFu
