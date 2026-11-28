import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59083 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104700 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 5]⟩,
      ⟨.or, [4, 6]⟩,
      ⟨.or, [3, 7]⟩,
      ⟨.or, [2, 8]⟩,
      ⟨.or, [1, 9]⟩,
      ⟨.or, [3, 5]⟩,
      ⟨.or, [2, 11]⟩,
      ⟨.and, [4, 12]⟩,
      ⟨.not, [13]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.or, [0, 15]⟩,
      ⟨.and, [1, 16]⟩,
      ⟨.not, [17]⟩,
      ⟨.and, [14, 18]⟩,
      ⟨.and, [10, 19]⟩], 20⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
