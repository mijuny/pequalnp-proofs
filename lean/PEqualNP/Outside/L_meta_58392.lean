import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58392

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 3]⟩,
    ⟨.and, [2, 3]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 15]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [9, 18]⟩], 19⟩

lemma witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2114622 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58392

open PEqualNP.Outside.L_meta_58392 in
theorem PEqualNP.Outside.L_meta_58392 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114622 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨witness, ?_, by decide, witness_eval⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp
