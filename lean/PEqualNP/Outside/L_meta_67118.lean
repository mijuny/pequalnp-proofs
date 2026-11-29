import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67118

private def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 16]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 18]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [7, 22]⟩,
    ⟨.and, [19, 23]⟩,
    ⟨.and, [15, 20]⟩,
    ⟨.and, [17, 21]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [26, 27]⟩,
    ⟨.or, [28, 29]⟩,
    ⟨.or, [30, 31]⟩
  ]
  output := 32

private theorem witness_monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

private theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt witness
  decide

private theorem witness_size : witness.size ≤ 29 := by
  decide

private theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59525070524 (6 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_67118

theorem PEqualNP.Outside.L_meta_67118 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 29 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59525070524 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67118.witness,
   PEqualNP.Outside.L_meta_67118.witness_monotone,
   PEqualNP.Outside.L_meta_67118.witness_readsBack,
   PEqualNP.Outside.L_meta_67118.witness_size,
   PEqualNP.Outside.L_meta_67118.witness_represents⟩
