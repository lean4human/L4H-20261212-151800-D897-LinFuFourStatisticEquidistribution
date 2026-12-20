import LFInvRight
import LFRow
import Mathlib.Data.Finset.Image

namespace LinFu

open Finset Letter

def invMCode (s i : ℕ) := 1 :: (List.replicate i 0 ++ List.replicate (s-i) 1)

def invMSet (s : ℕ) : Finset (List ℕ) :=
  (range (s+1)).image (invMCode s)

def invDSet : ℕ → Finset (List ℕ)
  | 0 => ∅
  | 1 => ∅
  | s+2 => ((invMSet s) ∪ (invDSet (s+1))).image (List.cons 0)

def invMasks (s : ℕ) : Letter → Finset (List ℕ)
  | .T => {List.replicate s 0}
  | .M => match s with
    | 0 => ∅
    | n+1 => invMSet n
  | .D => invDSet s

theorem safe_repeat {l : List ℕ} (hb : ∀ y ∈ l, y ≤ 1) :
    SafeAfter 1 l ↔ ∃ i ≤ l.length, l = List.replicate i 0 ++ List.replicate (l.length-i) 1 := by
  induction l with
  | nil => simp [SafeAfter]
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.forall_mem_cons.mp hb
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl
    · simp only [safe_cons, Nat.zero_ne_one, false_implies, and_true, ih hl, List.length_cons]
      constructor
      · rintro ⟨i,hi,h⟩
        refine ⟨i+1, Nat.succ_le_succ hi, ?_⟩
        rw [List.replicate_succ, Nat.succ_sub_succ_eq_sub, List.cons_append, h.symm]
      · rintro ⟨i,hi,h⟩
        cases i with
        | zero => simp [List.replicate_succ] at h
        | succ i =>
          rw [List.replicate_succ, Nat.succ_sub_succ_eq_sub, List.cons_append] at h
          exact ⟨i, Nat.le_of_succ_le_succ hi, (List.cons.inj h).2⟩
    · constructor
      · intro h
        have hall := (safe_cons ..).mp h |>.2 rfl
        have hrep : l = List.replicate l.length 1 := by
          apply List.eq_replicate_iff.mpr
          exact ⟨rfl,fun y hy => Nat.le_antisymm (hl _ hy) (hall _ hy)⟩
        refine ⟨0,Nat.zero_le _,?_⟩
        simp only [List.length_cons, Nat.sub_zero, List.replicate_zero, List.nil_append]
        rw [List.replicate_succ, hrep.symm]
      · rintro ⟨i,_,h⟩
        cases i with
        | succ => simp [List.replicate_succ] at h
        | zero =>
          have h1 : ∀ y ∈ 1::l, y = 1 := by
            simp only [List.replicate_zero, List.nil_append, Nat.sub_zero] at h
            exact (List.eq_replicate_iff.mp h).2
          intro i j hi hj _ _
          exact (h1 _ (List.getElem_mem hj)).symm.le

theorem safe_no110 (l : List ℕ) (hb : ∀ y ∈ l, y ≤ 1) (hs : SafeAfter 1 l) :
    No110 l := by
  intro i j k hi hj hk _ hjk eq
  have h := hb _ (List.getElem_mem hi)
  by_cases hz : l[i] = 0
  · exact hz ▸ Nat.zero_le _
  have he : l[i] = 1 := by omega
  rw [he]
  exact hs _ _ hj hk hjk (eq.symm.trans he)

theorem invMasks_M (s : ℕ) (m : List ℕ) :
    m ∈ invMSet s ↔ maskOK (s+1) m ∧ maskLetter m = .M := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hl := mem_range.mp hi
    let l := List.replicate i 0 ++ List.replicate (s-i) 1
    have he : l.length = s := by simp [l]; omega
    have hb : ∀ y ∈ l, y ≤ 1 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (List.eq_of_mem_replicate hy) ▸ Nat.zero_le _
      · exact (List.eq_of_mem_replicate hy).le
    have hs := (safe_repeat hb).mpr ⟨i,by omega,by rw [he]⟩
    change maskOK (s+1) (1::l) ∧ maskLetter (1::l) = .M
    exact ⟨⟨congrArg Nat.succ he,List.forall_mem_cons.mpr ⟨le_rfl,hb⟩,
      (no110_cons ..).mpr ⟨safe_no110 l hb hs,hs⟩⟩,by simp [maskLetter]⟩
  · rintro ⟨⟨h,hb,hs⟩,hm⟩
    cases m with
    | nil => simp at h
    | cons b l =>
      have ht : b = 1 := by
        unfold maskLetter at hm
        split at hm
        · contradiction
        · split at hm
          · rename_i he
            exact Option.some.inj he
          · contradiction
      subst b
      have he : l.length = s := Nat.succ.inj h
      obtain ⟨i,hi,hi'⟩ := (safe_repeat (List.forall_mem_cons.mp hb).2).mp
        ((no110_cons ..).mp hs).2
      rw [he] at hi hi'
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),congrArg (List.cons 1) hi'.symm⟩

theorem invMasks_D (s : ℕ) (m : List ℕ) :
    m ∈ invDSet s ↔ maskOK s m ∧ maskLetter m = .D := by
  induction s generalizing m with
  | zero =>
    constructor
    · simp [invDSet]
    · rintro ⟨⟨h,_,_⟩,hl⟩
      rw [List.eq_nil_of_length_eq_zero h] at hl
      simp [maskLetter] at hl
  | succ s ih =>
    have hmem : m ∈ invDSet (s+1) ↔
        ∃ l, m = 0::l ∧ maskOK s l ∧ 1 ∈ l := by
      cases s with
      | zero =>
        simp only [invDSet, notMem_empty, false_iff]
        rintro ⟨l,_,⟨h,_,_⟩,hm⟩
        simp [List.eq_nil_of_length_eq_zero h] at hm
      | succ s =>
        rw [invDSet, mem_image]
        apply exists_congr
        intro l
        rw [mem_union, invMasks_M, ih]
        by_cases hx : 1 ∈ l
        · by_cases hy : l.head? = some 1 <;> simp [maskLetter, hx, hy, eq_comm, and_comm]
        · simp [maskLetter, hx]
    rw [hmem]
    constructor
    · rintro ⟨l,rfl,⟨hs,hb,ho⟩,hm⟩
      exact ⟨⟨congrArg Nat.succ hs,List.forall_mem_cons.mpr ⟨by decide,hb⟩,
        (no110_zero ..).mpr ho⟩,by simp [maskLetter, hm]⟩
    · rintro ⟨⟨hs,hb,ho⟩,hm⟩
      cases m with
      | nil => simp at hs
      | cons b l =>
        obtain ⟨hb,hl⟩ := List.forall_mem_cons.mp hb
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl
        · refine ⟨l,rfl,⟨Nat.succ.inj hs,hl,(no110_zero ..).mp ho⟩,?_⟩
          by_contra he
          simp [maskLetter, he] at hm
        · simp [maskLetter] at hm

theorem mem_invMasks (s : ℕ) (a : Letter) (m : List ℕ) :
    m ∈ invMasks s a ↔ maskOK s m ∧ maskLetter m = a := by
  cases a with
  | T =>
    simp only [invMasks, mem_singleton]
    constructor
    · rintro rfl
      have hb : ∀ y ∈ List.replicate s 0, y = (0:ℕ) :=
        (List.eq_replicate_iff.mp (Eq.refl _)).2
      refine ⟨⟨List.length_replicate,fun y hy => by rw [hb _ hy]; decide,?_⟩,?_⟩
      · intro i j k hi hj hk _ _ _
        rw [hb _ (List.getElem_mem hi)]
        exact Nat.zero_le _
      · simp [maskLetter]
    · rintro ⟨⟨h,hb,_⟩,hm⟩
      refine List.eq_replicate_iff.mpr ⟨h,?_⟩
      intro y hy
      have ht := hb y hy
      by_contra hn
      have hi : y = 1 := by omega
      subst y
      simp [maskLetter, hy] at hm
      split at hm <;> contradiction
  | M =>
    cases s with
    | zero =>
      constructor
      · simp [invMasks]
      · rintro ⟨⟨h,_,_⟩,hm⟩
        simp [maskLetter, List.eq_nil_of_length_eq_zero h] at hm
    | succ n => exact invMasks_M n m
  | D => exact invMasks_D s m

end LinFu
