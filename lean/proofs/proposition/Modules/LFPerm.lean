import LFWord

namespace LinFu
open Letter
open scoped Classical
noncomputable section

def permAvoid (p : List Nat) : Prop :=
  ∀ (a b c d : List Nat) (x y z t : Nat),
    p = a ++ x :: y :: (b ++ z :: (c ++ t :: d)) → z < x → x < y → y < t → False

def permOK (p : List Nat) : Prop :=
  p.Perm (List.range p.length) ∧ permAvoid p

def isTop (l : List Nat) (y : Nat) : Prop :=
  ∃ u x, l = u ++ [x] ∧ x < y

def permLetter (p : List Nat) (y : Nat) : Letter :=
  if ∃ l r, p = l ++ y :: r ∧ isTop l y then T
  else if ∃ l r, p = l ++ y :: r ∧ ∀ x ∈ l, y < x then M
  else D

def permWord (p : List Nat) : Word :=
  (List.range p.length).reverse.map (permLetter p)

def permIsRmin (p : List Nat) (y : Nat) : Prop :=
  ∃ l r, p = l ++ y :: r ∧ ∀ x ∈ r, y < x

def permIsRmax (p : List Nat) (y : Nat) : Prop :=
  ∃ l r, p = l ++ y :: r ∧ ∀ x ∈ r, x < y

def permRmin (p : List Nat) : Nat := (p.filter fun x => decide (permIsRmin p x)).length
def permRmax (p : List Nat) : Nat := (p.filter fun x => decide (permIsRmax p x)).length

variable {l r u v : List Nat} {y : Nat}

theorem permUniqueSplit (hn : (l ++ y :: r).Nodup)
    (h : l ++ y :: r = u ++ y :: v) : l = u ∧ r = v := by
  rcases List.append_eq_append_iff.mp h with ⟨a, rfl, he⟩ | ⟨a, rfl, he⟩
  · cases a with
    | nil => simp_all
    | cons b a =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact False.elim ((List.nodup_cons.mp (List.pairwise_append.mp hn).2.1).1 (by simp [List.append_eq]))
  · rw [h] at hn
    cases a with
    | nil => simp_all
    | cons b a =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact False.elim ((List.nodup_cons.mp (List.pairwise_append.mp hn).2.1).1 (by simp [List.append_eq]))

theorem permAt_split (hn : (l ++ y :: r).Nodup) (P : List Nat → List Nat → Prop) :
    (∃ u v, l ++ y :: r = u ++ y :: v ∧ P u v) ↔ P l r := by
  constructor
  · rintro ⟨u,v,h,hp⟩
    obtain ⟨rfl,rfl⟩ := permUniqueSplit hn h
    exact hp
  · exact fun h => ⟨l,r,rfl,h⟩

theorem permLetter_split (hn : (l ++ y :: r).Nodup) :
    permLetter (l ++ y :: r) y =
      if isTop l y then T else if ∀ x ∈ l, y < x then M else D := by
  unfold permLetter
  simp only [permAt_split hn (fun a _ => isTop a y), permAt_split hn (fun a _ => ∀ x ∈ a, y < x)]

theorem permIsRmin_split (hn : (l ++ y :: r).Nodup) :
    permIsRmin (l ++ y :: r) y ↔ ∀ x ∈ r, y < x :=
  permAt_split hn (fun _ a => ∀ x ∈ a, y < x)

theorem permIsRmax_split (hn : (l ++ y :: r).Nodup) :
    permIsRmax (l ++ y :: r) y ↔ ∀ x ∈ r, x < y :=
  permAt_split hn (fun _ a => ∀ x ∈ a, x < y)

end
end LinFu
