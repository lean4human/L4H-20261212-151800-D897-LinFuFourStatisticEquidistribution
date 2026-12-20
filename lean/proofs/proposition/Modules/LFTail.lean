import LFTailMin
namespace LinFu
open Letter
open scoped Classical
noncomputable section

theorem tail_del_congr (k : Int) (b : Word) (f g : Word → Int)
    (hb : T ∉ b) (h : ∀ v : Word, T ∉ v → f v = g v) :
    delSum k b f = delSum k b g := by
  induction b generalizing f g with
  | nil => exact h [] hb
  | cons x b ih =>
    have hb' : T ∉ b := fun ht => hb (by simp [ht])
    have hx : ∀ v : Word, T ∉ v → f (x :: v) = g (x :: v) := by
      intro v hv
      exact h _ (fun ht => (List.mem_cons.mp ht).elim
        (fun e => hb (List.mem_cons.mpr (.inl e))) hv)
    have h₁ := ih (fun v => f (x :: v)) (fun v => g (x :: v)) hb' hx
    cases x <;> simp only [delSum,h₁,ih f g hb' h]

theorem tail_B (q : Int) (a b : Word) (hb : T ∉ b) :
    pB q (a ++ b ++ [M]) - q * pB q (a ++ b) =
    delSum q b (fun v => tailF q false a [] (v ++ [M])) := by
  have h := (tail_min_diff q false a b).trans
    (tail_expand q false a b [M] hb (by simp) (by simp))
  simpa only [tailFull,tailRate,List.append_assoc,Bool.false_eq_true,ite_false] using h

theorem tail_G (q : Int) (a b : Word) (hb : T ∉ b) :
    pG q a (b ++ [M]) - pG q a b =
    delSum 1 b (fun v => tailF q false a [] (v ++ [M])) := by
  have h := (tail_min_diff q true a b).trans
    (tail_expand q true a b [M] hb (by simp) (by simp))
  simpa only [tailFull,tailRate,ite_true,Int.one_mul] using h

theorem pG_terminal (q : Int) (a b : Word) (hb : T ∉ b) :
    pG q a (b ++ [M]) - pG q a b =
      delSum (1-q) b (fun v => pB q (a ++ v ++ [M]) - q * pB q (a ++ v)) := by
  rw [tail_G q a b hb]
  refine Eq.trans ?_ (tail_del_congr (1-q) b _ _ hb
    (fun v hv => (tail_B q a v hv).symm))
  rw [delSum_comp, show (1 : Int) - q + q = 1 by omega]

end
end LinFu
