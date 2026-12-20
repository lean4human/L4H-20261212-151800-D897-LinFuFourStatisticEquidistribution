import LFPermOrder

namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {p s l r : List Nat} {w : Word} {m x : Nat}

theorem permFirst (hp : p.Perm (s ++ [m])) (hd : p.Nodup)
    (hw : s.map (permLetter p) = w) (hn : M ∉ w) : ∃ r, p = m :: r := by
  cases p with
  | nil =>
    have h := hp.length_eq
    simp at h
  | cons x r =>
    have hx := hp.mem_iff.mp (List.mem_cons_self (a := x) (l := r))
    rcases List.mem_append.mp hx with hx | hx
    · have he := permLetter_min (l := []) hd (by simp)
      exact False.elim (hn (hw ▸ List.mem_map.mpr ⟨x,hx,he⟩))
    · exact ⟨r,by rw [List.mem_singleton.mp hx]⟩

theorem permLater (hd : (l ++ m :: r).Nodup)
    (hx : x ∈ r) (hm : m < x) : permLetter (l ++ m :: r) x ≠ M := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  rw [show m :: (a ++ x :: b) = (m :: a) ++ x :: b from rfl,← List.append_assoc] at hd ⊢
  have h : ¬ (∀ z ∈ l ++ m :: a, x < z) := fun h => Nat.lt_asymm hm (h m (by simp))
  rw [permLetter_split hd,ite_eq_right h]
  split <;> decide

theorem permMaxTop (hd : (l ++ m :: r).Nodup)
    (hx : x ∈ r) (hm : m < x) (ht : ∀ z ∈ r, z ≤ x) :
    permLetter (l ++ m :: r) x = T := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  rw [permLetter_T]
  by_cases ha : a = []
  · subst a
    exact ⟨l,m,b,rfl,hm⟩
  · obtain ⟨a,y,rfl⟩ : ∃ u y, a = u ++ [y] := by
      cases he : a.reverse with
      | nil => exact False.elim (ha (by simpa using congrArg List.reverse he))
      | cons y t => exact ⟨t.reverse,y,by simpa using congrArg List.reverse he⟩
    have hy := ht y (by simp)
    have hd' : (l ++ m :: (a ++ y :: x :: b)).Nodup := by simpa using hd
    have hd'' := permNdRight (l := a) (List.nodup_cons.mp (permNdRight hd')).2
    have hne : y ≠ x := fun he => (List.nodup_cons.mp hd'').1 (by simp [he])
    exact ⟨l ++ m :: a,y,b,by simp,by omega⟩

end
end LinFu
