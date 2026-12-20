import LFPermRelabel
import LFDelete
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LinFu
open Letter
open scoped Classical
noncomputable section

def tailEnd (s p : List Nat) : Prop :=
  ∃ l x, p = l ++ [x] ∧ x ∈ s

def tailSet (s : List Nat) (w : Word) (u : List Nat) :=
  (permSet s w).filter (tailEnd u)

theorem mem_tailSet {s u p : List Nat} {w : Word} :
    p ∈ tailSet s w u ↔ p ∈ permSet s w ∧ tailEnd u p :=
  Finset.mem_filter

def tailWeight (q : Int) (high : Bool) (s p : List Nat) : Int :=
  q ^ (if high then permHigh s p else permRmax p)

def tailSum (q : Int) (high : Bool) (s : List Nat) (w : Word) (n k : Nat) :=
  ∑ p ∈ tailSet s w (s.take k), tailWeight q high (s.take n) p

variable {s t p u : List Nat} {w : Word} {f g : Nat → Nat}

theorem tailEnd_snoc {x : Nat} : tailEnd u (p ++ [x]) ↔ x ∈ u := by
  constructor
  · rintro ⟨l,y,h,hy⟩
    have e : x = y := by simpa using congrArg List.getLast? h
    exact e.symm ▸ hy
  · exact fun h => ⟨p,x,rfl,h⟩

theorem tailEnd_map (h : tailEnd u p) (f : Nat → Nat) :
    tailEnd (u.map f) (p.map f) := by
  obtain ⟨l,x,rfl,hx⟩ := h
  exact ⟨l.map f,f x,by simp,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem tailSet_map (hs : DecValues s) (ht : DecValues t)
    (hf : s.map f = t) (hg : t.map g = s) {k : Nat}
    (hp : p ∈ tailSet s w (s.take k)) : p.map f ∈ tailSet t w (t.take k) := by
  obtain ⟨h,h'⟩ := mem_tailSet.mp hp
  refine mem_tailSet.mpr ⟨permSet_map hs ht hf hg h,?_⟩
  simpa only [List.map_take,hf] using tailEnd_map h' f

theorem tailSum_eq (hs : DecValues s) (ht : DecValues t)
    (hl : s.length = t.length) (q : Int) (high : Bool) (w : Word) (n k : Nat) :
    tailSum q high s w n k = tailSum q high t w n k := by
  obtain ⟨f,hf⟩ := existsValueMap hs.nd hl
  obtain ⟨g,hg⟩ := existsValueMap ht.nd hl.symm
  have hfg : (s.map f).map g = s := by rw [hf,hg]
  have hgf : (t.map g).map f = t := by rw [hg,hf]
  have ht' : DecValues (s.map f) := by rw [hf]; exact ht
  refine Finset.sum_bij (fun p _ => p.map f)
    (fun _ hp => tailSet_map hs ht hf hg hp) ?_ ?_ ?_
  · intro p hp p' hp' he
    have h := congrArg (List.map g) he
    rwa [undoValueMap hfg (mem_permSet.mp (mem_tailSet.mp hp).1).1.subset,
         undoValueMap hfg (mem_permSet.mp (mem_tailSet.mp hp').1).1.subset] at h
  · intro p hp
    exact ⟨p.map g,tailSet_map ht hs hg hf hp,
      undoValueMap hgf (mem_permSet.mp (mem_tailSet.mp hp).1).1.subset⟩
  · intro p hp
    have h := (mem_permSet.mp (mem_tailSet.mp hp).1).1
    have hx : permRmax (p.map f) = permRmax p := by
      apply filterMap_len
      intro x hx
      simp only [permIsRmax_map hs ht' h (h.subset hx)]
    have hh : permHigh (t.take n) (p.map f) = permHigh (s.take n) p := by
      rw [← hf,← List.map_take]
      apply filterMap_len
      intro x hx
      simp only [permIsRmax_map hs ht' h (List.mem_of_mem_take hx)]
    simp only [tailWeight,hh,hx]

theorem tailEnd_join {x : Nat} (p : List Nat) :
    tailEnd (u ++ [x]) p ↔ tailEnd u p ∨ tailEnd [x] p := by
  cases p using List.reverseRecOn with
  | nil => simp [tailEnd]
  | append_singleton p y => simp [tailEnd_snoc]

theorem tail_partition (s : List Nat) (w : Word) (u : List Nat) {x : Nat}
    (hx : x ∉ u) (F : List Nat → Int) :
    (∑ p ∈ tailSet s w (u ++ [x]), F p) =
    (∑ p ∈ tailSet s w u, F p) + ∑ p ∈ tailSet s w [x], F p := by
  have hu : tailSet s w (u ++ [x]) = tailSet s w u ∪ tailSet s w [x] := by
    ext p
    simp only [Finset.mem_union,mem_tailSet,tailEnd_join, and_or_left]
  have hd : Disjoint (tailSet s w u) (tailSet s w [x]) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨l,y,rfl,hy⟩ := (mem_tailSet.mp h1).2
    have he := tailEnd_snoc.mp (mem_tailSet.mp h2).2
    exact hx ((List.mem_singleton.mp he) ▸ hy)
  rw [hu, Finset.sum_union hd]

def tailF (q : Int) (high : Bool) (a b c : Word) :=
  tailSum q high (permRange (a ++ b ++ c).length) (a ++ b ++ c) a.length (a ++ b).length

theorem tailF_eq (q : Int) (high : Bool) (a b c : Word) (u v : List Nat)
    (h : DecValues (u ++ v)) (hu : u.length = (a ++ b).length)
    (hv : v.length = c.length) :
    tailF q high a b c =
    ∑ p ∈ tailSet (u ++ v) (a ++ b ++ c) u, tailWeight q high (u.take a.length) p := by
  rw [tailF,tailSum_eq (decRange _) h (by simp [permRange,hv,hu,Nat.add_assoc])]
  rw [tailSum,← hu,List.take_left,
    List.take_append_of_le_length (show a.length ≤ u.length by simp [hu])]

def tailRate (q : Int) (high : Bool) : Int := if high then 1 else q

end
end LinFu
