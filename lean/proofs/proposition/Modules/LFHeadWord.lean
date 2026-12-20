import LFReplace
import LFPermFirst
import LFPermTrace

namespace LinFu
open Letter
open scoped Classical

private theorem replaceMin_at (u v : Word) (h : M ∉ u) :
    replaceMin (u ++ M :: v) =
      u ++ T :: v.map (fun l => if l = M then D else l) := by
  induction u with
  | nil => rfl
  | cons x t ih =>
    simp only [List.mem_cons, not_or] at h
    cases x with
    | M => exact (h.1 rfl).elim
    | T | D => simp [replaceMin, ih h.2]

private theorem later_change {m y x : Nat} {r : List Nat}
    (hd : (m :: y :: r).Nodup) (hx : x ∈ r) (hm : m < x) :
    permLetter (m :: y :: r) x =
    if permLetter (y :: r) x = M then D else permLetter (y :: r) x := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have hd' := (List.nodup_cons.mp hd).2
  have h : ¬ (∀ z ∈ m :: y :: a, x < z) := fun h => Nat.lt_asymm hm (h m (by simp))
  rw [show y :: (a ++ x :: b) = (y :: a) ++ x :: b from rfl] at hd hd' ⊢
  have ht : isTop (m :: y :: a) x ↔ isTop (y :: a) x :=
    isTop_append [m] (r := y :: a) (by simp)
  rw [show m :: ((y :: a) ++ x :: b) = (m :: y :: a) ++ x :: b from rfl] at hd ⊢
  rw [permLetter_split (l := m :: y :: a) hd, permLetter_split (l := y :: a) hd',
    ht, ite_eq_right h]
  split <;> simp

theorem headWord {p s : List Nat} {m : Nat} (hd : DecValues (s ++ [m]))
    (hp : p.Perm s) :
    s.map (permLetter (m :: p)) = replaceMin (s.map (permLetter p)) := by
  have ds := (decAppend hd).1
  have hn := hp.nodup_iff.mpr ds.nd
  have hm : ∀ x ∈ p, m < x := fun x hx => decMin hd x (hp.mem_iff.mp hx)
  have hnd : (m :: p).Nodup := List.nodup_cons.mpr
    ⟨fun h => Nat.lt_irrefl m (hm m h),hn⟩
  cases p with
  | nil =>
    have he := hp.length_eq
    simp at he
    rw [List.length_eq_zero_iff.mp he.symm]
    rfl
  | cons y r =>
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mp List.mem_cons_self)
    have hr : ∀ x ∈ u ++ v, x ∈ r := by
      intro x hx
      have e := hp.trans (List.perm_middle (a := y) (l₁ := u) (l₂ := v))
      exact (e.cons_inv.mem_iff).mpr hx
    have high : ∀ x ∈ u, permLetter (y :: r) x ≠ M :=
      fun x hx => permLater (l := []) hn (hr x (List.mem_append_left _ hx))
        ((decAppend ds).2.2 x hx y (by simp))
    have low : ∀ x ∈ u ++ v, permLetter (m :: y :: r) x =
        if permLetter (y :: r) x = M then D else permLetter (y :: r) x :=
      fun x hx => later_change hnd (hr x hx) (hm x (by simp [hr x hx]))
    have hy : permLetter (m :: y :: r) y = T :=
      (permLetter_T _ _).mpr ⟨[],m,r,rfl,hm y (by simp)⟩
    have hy' : permLetter (y :: r) y = M := permLetter_min (l := []) hn (by simp)
    have hu : M ∉ u.map (permLetter (y :: r)) := by
      intro h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      exact high x hx he
    rw [List.map_append, List.map_append, List.map_cons, List.map_cons, hy, hy',
      replaceMin_at _ _ hu, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro x hx
      rw [low x (by simp [hx]),ite_eq_right (high x hx)]
    · congr 1
      exact List.map_congr_left fun x hx => low x (by simp [hx])

end LinFu
