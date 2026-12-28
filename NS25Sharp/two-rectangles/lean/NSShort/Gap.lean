import NSShort.Exact

/-!
# The gap identity

All counts are natural numbers. The identity itself is in ℤ, even before
a pivot is chosen. Only the deductions from it need q + W ≤ 1.
-/
noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame} {a b c : ℕ}

def Saturated (I : ℕ → ℕ → ℕ → Prop) : Prop :=
  (Soc I).ncard + 2 = (MinGen I).ncard + (FullGen I).ncard

/-- Equation (2), once the two exact counts for the pivot are known. -/
theorem gap_identity {I : ℕ → ℕ → ℕ → Prop} {ρ t W N : ℕ}
    (hμ : (MinGen I).ncard = ρ + W)
    (ht : (Soc I).ncard = t + N)
    (hb : (Soc I).ncard + 2 ≤ (MinGen I).ncard + (FullGen I).ncard) :
    (ρ : ℤ) - 1 - t = (1 - ((FullGen I).ncard : ℤ) - W) + unusedTags I + N := by
  unfold unusedTags
  omega

theorem mono_gap (h0 : internalLoad B F.w = 0) :
    (Presentation.rho Gamma : ℤ) - 1 - Gamma.asRelativeIdeal.idealType =
      (1 - ((FullGen (J B F)).ncard : ℤ)) + unusedTags (J B F) := by
  obtain ⟨-, -, hμ, hb, ht⟩ := mono_counts h0
  simpa using gap_identity (I := J B F) (ρ := Presentation.rho Gamma)
    (t := Gamma.asRelativeIdeal.idealType) (W := 0) (N := 0) hμ ht.symm hb

theorem mono_type (h0 : internalLoad B F.w = 0) :
    Gamma.asRelativeIdeal.idealType + 2 ≤ Presentation.rho Gamma + (FullGen (J B F)).ncard := by
  have := mono_gap h0
  omega

theorem mono_equality_iff (h0 : internalLoad B F.w = 0) :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma ↔
      (FullGen (J B F)).ncard = 1 ∧ Saturated (J B F) := by
  have := mono_gap h0
  have := mono_full_le_one h0
  obtain ⟨-, -, -, hb, -⟩ := mono_counts h0
  unfold Saturated
  unfold unusedTags at *
  omega

namespace Tie
variable (T : Tie B F a b c)
include T

theorem generator_count (hf : (Wrap B F a).Finite) :
    (MinGen (Ini B F a)).ncard = Presentation.rho Gamma + (Wrap B F a).ncard := by
  obtain ⟨hm, -, h, -⟩ := T.counts hf
  exact le_antisymm h (T.minGen_ge hm)

theorem socle_count (hf : (Wrap B F a).Finite) :
    (Soc (Ini B F a)).ncard = Gamma.asRelativeIdeal.idealType +
      (Soc (Ini B F a) \ TrueSoc B F (Ini B F a)).ncard := by
  obtain ⟨-, hs, -, -, hle⟩ := T.counts hf
  have hge := type_ge B F (Ini B F a) (fun _ _ _ h => Or.inl h) (fun p p' hp hp' hw => by
    have hp := not_or.1 hp
    have hp' := not_or.1 hp'
    exact rel_eq (not_le.1 hp.2) (not_le.1 hp'.2)
      (T.nf _ _ hw (not_J_iff_avoid.1 hp.1)))
  have hsub : TrueSoc B F (Ini B F a) ⊆ Soc (Ini B F a) := fun _ h => h.1
  have := Set.ncard_sdiff_add_ncard_of_subset hsub hs
  omega

/-- For a tie, W and N count actual sets, with no fibre-size hypothesis. -/
theorem gap_identity (hf : (Wrap B F a).Finite) :
    (Presentation.rho Gamma : ℤ) - 1 - Gamma.asRelativeIdeal.idealType =
      (1 - ((FullGen (Ini B F a)).ncard : ℤ) - (Wrap B F a).ncard) +
      unusedTags (Ini B F a) + (Soc (Ini B F a) \ TrueSoc B F (Ini B F a)).ncard := by
  exact NSShort.gap_identity (T.generator_count hf) (T.socle_count hf) (T.counts hf).2.2.2.1

theorem equality_iff (hfull : FullGen (Ini B F a) = ∅)
    (hf : (Wrap B F a).Finite) (hW : (Wrap B F a).ncard ≤ 1) :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma ↔
      (Wrap B F a).ncard = 1 ∧
      (Soc (Ini B F a) \ TrueSoc B F (Ini B F a)).ncard = 0 ∧ Saturated (Ini B F a) := by
  have h := T.gap_identity hf
  have hb := (T.counts hf).2.2.2.1
  unfold Saturated
  unfold unusedTags at h
  rw [hfull, Set.ncard_empty] at h hb ⊢
  omega

theorem no_wrap (hfull : FullGen (Ini B F a) = ∅) (hW : Wrap B F a = ∅) :
    Gamma.asRelativeIdeal.idealType + 2 ≤ Presentation.rho Gamma := by
  have h := T.gap_identity (by rw [hW]; exact Set.finite_empty)
  simp only [hfull, hW, Set.ncard_empty] at h
  omega

end Tie
end NSShort
