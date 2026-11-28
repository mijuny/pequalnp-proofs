import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58465 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180250 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 4]⟩,
      ⟨.or, [3, 6]⟩,
      ⟨.or, [2, 7]⟩,
      ⟨.or, [1, 8]⟩,
      ⟨.or, [2, 4]⟩,
      ⟨.or, [1, 10]⟩,
      ⟨.and, [3, 11]⟩,
      ⟨.or, [5, 12]⟩,
      ⟨.or, [0, 1]⟩,
      ⟨.and, [2, 14]⟩,
      ⟨.or, [13, 15]⟩,
      ⟨.not, [16]⟩,
      ⟨.and, [9, 17]⟩], 18⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
