import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59233

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [1]⟩,
    ⟨.and, [3, 5]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [0, 1]⟩,
    ⟨.or, [0, 1]⟩, ⟨.and, [16, 6]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [9, 19]⟩], 20⟩

lemma witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (277007934 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_59233

open PEqualNP.Outside.L_meta_59233 in
theorem PEqualNP.Outside.L_meta_59233 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007934 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨witness, ?_, by decide, witness_eval⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not]
