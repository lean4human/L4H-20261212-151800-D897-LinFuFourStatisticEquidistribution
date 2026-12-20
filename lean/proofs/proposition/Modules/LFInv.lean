import LFWord
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

namespace LinFu

def InvOK (e : List ℕ) : Prop :=
  (∀ i (hi : i < e.length), e[i] ≤ i) ∧
  ∀ i j k (hi : i < e.length) (hj : j < e.length) (hk : k < e.length),
    i < j → j < k → e[i] = e[j] → e[i] ≤ e[k]

def invLetter (e : List ℕ) (i : ℕ) : Letter :=
  if i ∉ e then .T else if e[i]? = some i then .M else .D

def invWord (e : List ℕ) : Word := (List.range e.length).reverse.map (invLetter e)

def invZeros (e : List ℕ) : ℕ := e.count 0

def invRight (e : List ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin e.length =>
    ∀ j : Fin e.length, i < j → e[i.val] < e[j.val]).card

theorem invRight_eq (e : List ℕ) :
    invRight e = (Finset.univ.filter fun i : Fin e.length =>
      ∀ j : Fin e.length, i < j → e[i.val] < e[j.val]).card := rfl

end LinFu
