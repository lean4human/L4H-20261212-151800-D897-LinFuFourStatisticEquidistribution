import LFPermSplit

namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {l r p : List Nat} {x m : Nat}

theorem permNdLeft (hn : (l ++ r).Nodup) : l.Nodup :=
  (List.pairwise_append.mp hn).1

theorem permNdRight (hn : (l ++ r).Nodup) : r.Nodup :=
  (List.pairwise_append.mp hn).2.1

theorem permLetter_left (hn : (l ++ r).Nodup) (hx : x ∈ l) :
    permLetter (l ++ r) x = permLetter l x := by
  have hn' := permNdLeft hn
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  rw [List.append_assoc,List.cons_append] at hn ⊢
  rw [permLetter_split hn,permLetter_split hn']

theorem permLetter_min (hn : (l ++ m :: r).Nodup) (hm : ∀ x ∈ l, m < x) :
    permLetter (l ++ m :: r) m = M := by
  have ht : ¬ isTop l m := by
    rintro ⟨u,x,rfl,hx⟩
    have := hm x (by simp)
    omega
  rw [permLetter_split hn,ite_eq_right ht,ite_eq_left hm]

theorem isTop_append (l : List Nat) (hr : r ≠ []) :
    isTop (l ++ r) x ↔ isTop r x := by
  constructor
  · rintro ⟨u,y,he,hy⟩
    rcases List.append_eq_append_iff.mp he with ⟨a,_,ha⟩ | ⟨a,_,ha⟩
    · exact ⟨a,y,ha,hy⟩
    · cases a with
      | nil => exact ⟨[],y,ha.symm,hy⟩
      | cons z s =>
        have h := (List.cons.inj ha).2
        have he : s ++ r = [] := h.symm
        exact False.elim (hr (List.append_eq_nil_iff.mp he).2)
  · rintro ⟨u,y,rfl,hy⟩
    exact ⟨l ++ u,y,by simp,hy⟩

theorem permLetter_right (hn : (l ++ m :: r).Nodup)
    (hml : ∀ y ∈ l, m < y) (hmr : ∀ y ∈ r, m < y) (hx : x ∈ m :: r) :
    permLetter (l ++ m :: r) x = permLetter (m :: r) x := by
  have hn' := permNdRight hn
  rcases List.mem_cons.mp hx with rfl | hx
  · rw [permLetter_min hn hml]
    exact (permLetter_min (l := []) hn' (by simp)).symm
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have hmx := hmr x (by simp)
  have h1 : ¬ (∀ y ∈ m :: a, x < y) := fun h => Nat.lt_asymm hmx (h m (by simp))
  have h2 : ¬ (∀ y ∈ l ++ m :: a, x < y) := fun h => Nat.lt_asymm hmx (h m (by simp))
  rw [show m :: (a ++ x :: b) = (m :: a) ++ x :: b from rfl] at hn hn' ⊢
  rw [← List.append_assoc] at hn ⊢
  rw [permLetter_split hn,permLetter_split hn',isTop_append l (by simp),ite_eq_right h1,ite_eq_right h2]

theorem permRmin_right (hn : (l ++ r).Nodup) (hx : x ∈ r) :
    permIsRmin (l ++ r) x ↔ permIsRmin r x := by
  have hn' := permNdRight hn
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  rw [← List.append_assoc] at hn ⊢
  rw [permIsRmin_split hn,permIsRmin_split hn']

theorem permRmax_right (hn : (l ++ r).Nodup) (hx : x ∈ r) :
    permIsRmax (l ++ r) x ↔ permIsRmax r x := by
  have hn' := permNdRight hn
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  rw [← List.append_assoc] at hn ⊢
  rw [permIsRmax_split hn,permIsRmax_split hn']

theorem permRmax_left (hn : (l ++ r).Nodup) (hx : x ∈ l) :
    permIsRmax (l ++ r) x ↔ permIsRmax l x ∧ ∀ t ∈ r, t < x := by
  have hn' := permNdLeft hn
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  rw [List.append_assoc,List.cons_append] at hn ⊢
  rw [permIsRmax_split hn,permIsRmax_split hn']
  simp [or_imp,forall_and]

theorem permRmin_left (hn : (l ++ m :: r).Nodup) (hx : x ∈ l) (hm : m < x) :
    ¬ permIsRmin (l ++ m :: r) x := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  rw [List.append_assoc,List.cons_append] at hn ⊢
  rw [permIsRmin_split hn]
  exact fun h => Nat.lt_asymm hm (h m (by simp))

theorem permRmin_split (hn : (l ++ m :: r).Nodup) (hml : ∀ x ∈ l, m < x) :
    permRmin (l ++ m :: r) = permRmin (m :: r) := by
  unfold permRmin
  rw [List.filter_append,show l.filter (fun x => decide (permIsRmin (l ++ m :: r) x)) = [] from
    List.filter_eq_nil_iff.mpr (fun x hx => by simp [permRmin_left hn hx (hml x hx)]),
    List.nil_append]
  exact congrArg List.length (List.filter_congr fun x hx => by simp [permRmin_right hn hx])

def permRmaxAbove (l r : List Nat) : Nat :=
  (l.filter (fun x => decide (permIsRmax l x ∧ ∀ y ∈ r, y < x))).length

theorem permRmax_join (hn : (l ++ r).Nodup) :
    permRmax (l ++ r) = permRmaxAbove l r + permRmax r := by
  unfold permRmax permRmaxAbove
  rw [List.filter_append,List.length_append]
  congr 1
  · exact congrArg List.length (List.filter_congr fun x hx => by simp [permRmax_left hn hx])
  · exact congrArg List.length (List.filter_congr fun x hx => by simp [permRmax_right hn hx])

theorem permRmax_last (hn : (l ++ [m]).Nodup) (hm : ∀ x ∈ l, m < x) :
    permRmax (l ++ [m]) = permRmax l + 1 := by
  have h1 : permRmax [m] = 1 := by
    have h : permIsRmax [m] m := ⟨[],[],rfl,by simp⟩
    simp [permRmax,h]
  rw [permRmax_join hn,h1]
  exact congrArg (· + 1) (congrArg List.length
    (List.filter_congr fun x hx => by simp [hm x hx]))

theorem permRmin_last (hn : (l ++ [m]).Nodup) (hm : ∀ x ∈ l, m < x) :
    permRmin (l ++ [m]) = 1 := by
  rw [permRmin_split hn hm]
  have h : permIsRmin [m] m := ⟨[],[],rfl,by simp⟩
  simp [permRmin,h]

end
end LinFu
