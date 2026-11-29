import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70144

private def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [19, 20]⟩
  ]
  output := 21

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt witness
  decide

private theorem witness_size : witness.size ≤ 12 := by
  decide

private theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790118 (5 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_70144

theorem PEqualNP.Outside.L_meta_70144 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790118 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_70144.witness,
   PEqualNP.Outside.L_meta_70144.witness_basis,
   PEqualNP.Outside.L_meta_70144.witness_readsBack,
   PEqualNP.Outside.L_meta_70144.witness_size,
   PEqualNP.Outside.L_meta_70144.witness_represents⟩
