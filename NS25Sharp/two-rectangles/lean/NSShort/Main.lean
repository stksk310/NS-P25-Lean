import NSShort.Positive

/-! # The sharp type bound -/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup}

theorem exists_frame (w : Fin 4) : ∃ F : Frame, F.w = w := by
  obtain ⟨x, y, z, h1, h2, h3, h4, h5, h6⟩ : ∃ x y z : Fin 4,
      w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by decide +revert
  exact ⟨⟨w, x, y, z, h1, h2, h3, h4, h5, h6⟩, rfl⟩

/-- `t ≤ ρ - 1` for displayed minimal generators. -/
theorem type_succ_le_rho (B : Data Gamma) :
    Gamma.asRelativeIdeal.idealType + 1 ≤ Presentation.rho Gamma := by
  by_cases h : ∃ i, internalLoad B i = 0
  · obtain ⟨i, hi⟩ := h
    obtain ⟨F, rfl⟩ := exists_frame i
    have := mono_type hi
    have := mono_full_le_one hi
    omega
  · push Not at h
    have := positive_bound (B := B) (fun i => Nat.pos_of_ne_zero (h i))
    omega

/-- **NS-SHARP.** The type of a numerical semigroup of embedding dimension four is at most
the number of minimal relations minus one. -/
theorem ns_sharp_short (Gamma : NumericalSemigroup)
    (he : CoarseP25.HasEmbeddingDimensionFour Gamma) :
    Gamma.asRelativeIdeal.idealType ≤ Presentation.rho Gamma - 1 := by
  obtain ⟨m, a, b, c, h⟩ := he
  have := type_succ_le_rho (Data.ofFourTuple Gamma m a b c h 0)
  omega

end NSShort
