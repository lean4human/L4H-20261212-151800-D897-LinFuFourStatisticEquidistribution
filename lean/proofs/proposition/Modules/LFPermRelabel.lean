import LFPermOrder
import LFPermFiber

namespace LinFu
open Letter
open scoped Classical
noncomputable section

variable {s t p : List Nat} {w : Word} {f g : Nat → Nat}

theorem decRange (n : Nat) : DecValues (permRange n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [permRange,List.range_succ,List.reverse_append]
    exact List.pairwise_cons.mpr ⟨fun _ hx => List.mem_range.mp (List.mem_reverse.mp hx),ih⟩

theorem permSet_map (hs : DecValues s) (ht : DecValues t)
    (hf : s.map f = t) (hg : t.map g = s)
    (hp : p ∈ permSet s w) : p.map f ∈ permSet t w := by
  obtain ⟨h1,h2,h3⟩ := mem_permSet.mp hp
  have h4 : (p.map f).Perm t := hf ▸ h1.map f
  refine mem_permSet.mpr ⟨h4,?_,?_⟩
  · apply permAvoid_of_map ht (f := g) (by rw [hg]; exact hs) h4.subset
    rw [undoValueMap (show (s.map f).map g = s by rw [hf,hg]) h1.subset]
    exact h2
  · rw [← hf,List.map_map,← h3]
    exact List.map_congr_left fun _ hx => permLetter_map hs (by rw [hf]; exact ht) h1 hx

theorem sum_permSet_eq (hs : DecValues s) (ht : DecValues t)
    (hl : s.length = t.length) (w : Word) (n : Nat) (F : Nat → Nat → Nat → Int) :
    (∑ p ∈ permSet s w, F (permRmin p) (permRmax p) (permHigh (s.take n) p)) =
    ∑ p ∈ permSet t w, F (permRmin p) (permRmax p) (permHigh (t.take n) p) := by
  obtain ⟨f,hf⟩ := existsValueMap hs.nd hl
  obtain ⟨g,hg⟩ := existsValueMap ht.nd hl.symm
  have hfg : (s.map f).map g = s := by rw [hf,hg]
  have hgf : (t.map g).map f = t := by rw [hg,hf]
  have ht' : DecValues (s.map f) := by rw [hf]; exact ht
  refine Finset.sum_bij (fun p _ => p.map f)
    (fun _ hp => permSet_map hs ht hf hg hp) ?_ ?_ ?_
  · intro p hp p' hp' he
    have h := congrArg (List.map g) he
    rwa [undoValueMap hfg (mem_permSet.mp hp).1.subset,
         undoValueMap hfg (mem_permSet.mp hp').1.subset] at h
  · intro p hp
    exact ⟨p.map g,permSet_map ht hs hg hf hp,undoValueMap hgf (mem_permSet.mp hp).1.subset⟩
  · intro p hp
    have h := (mem_permSet.mp hp).1
    have hm : permRmin (p.map f) = permRmin p := by
      apply filterMap_len
      intro x hx
      simp only [permIsRmin_map hs ht' h (h.subset hx)]
    have hx : permRmax (p.map f) = permRmax p := by
      apply filterMap_len
      intro x hx
      simp only [permIsRmax_map hs ht' h (h.subset hx)]
    have hh : permHigh (t.take n) (p.map f) = permHigh (s.take n) p := by
      rw [← hf,← List.map_take]
      apply filterMap_len
      intro x hx
      simp only [permIsRmax_map hs ht' h (List.mem_of_mem_take hx)]
    rw [hm,hx,hh]

theorem permSum_eq (q : Int) (w : Word) (f : Nat → Int)
    (hs : DecValues s) (h : s.length = w.length + 1) :
    permSum q w f = ∑ p ∈ permSet s (w ++ [M]), q ^ permRmax p * f (permRmin p) :=
  sum_permSet_eq (decRange (w ++ [M]).length) hs (by simp [permRange,h])
    (w ++ [M]) 0 (fun m j _ => q ^ j * f m)

theorem pB_eq (q : Int) (w : Word) (hs : DecValues s) (h : s.length = w.length) :
    pB q w = ∑ p ∈ permSet s w, q ^ permRmax p :=
  sum_permSet_eq (decRange w.length) hs (by simp [permRange,h]) w 0 (fun _ j _ => q ^ j)

theorem pG_eq (q : Int) (a b : Word) (hs : DecValues s) (h : s.length = (a ++ b).length) :
    pG q a b = ∑ p ∈ permSet s (a ++ b), q ^ permHigh (s.take a.length) p :=
  sum_permSet_eq (decRange (a ++ b).length) hs (by simp [permRange,h])
    (a ++ b) a.length (fun _ _ j => q ^ j)

end
end LinFu
