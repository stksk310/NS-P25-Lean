import NSShort.TwoRectangles

/-! # The rightmost top corner decides the entire correction. -/
noncomputable section
namespace NSShort.Tie
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame}
  {a b c m : ℕ} (T : Tie B F a b c)
  (hcase : 0 < c ∨ Pair B F.w F.z) (hW : (Wrap B F a).Subsingleton)
  (hp : (0,b+m,c) ∈ Wrap B F a) (hm : 0 < m) (hfull : FullGen (Ini B F a) = ∅)
include T hcase hW hp hm hfull

theorem unique_corner :
    Corners B F a = {(m-1,height B F a - 1)} := by
  have hh := T.height_bounds.1
  ext ⟨u,d⟩
  simp only [Corners,Set.mem_ofPred_eq,Set.mem_singleton_iff,Prod.mk.injEq]
  simp only [T.top_rectangle hcase hW hp hm hfull]
  omega

/-- The extra set itself, including the location of the point when it exists. -/
theorem corner_set :
    Soc (Ini B F a) \ TrueSoc B F (Ini B F a) =
      if c + height B F a ≤ zLimit B F then {(a-1,m-1,height B F a - 1)} else ∅ := by
  have hh := T.height_bounds.1
  have hcorner := T.unique_corner hcase hW hp hm hfull
  have hs (u d : ℕ) : (a-1,u,d) ∈ Soc (Ini B F a) ↔
      u = m-1 ∧ d = height B F a - 1 := by
    rw [← T.corner_iff, hcorner, Set.mem_singleton_iff, Prod.mk.injEq]
  ext ⟨r,u,d⟩
  have hmem : (r,u,d) ∈ Soc (Ini B F a) \ TrueSoc B F (Ini B F a) ↔
      r = a-1 ∧ u = m-1 ∧ d = height B F a - 1 ∧ c + height B F a ≤ zLimit B F := by
    have hc := (T.two_rectangles hcase hW hp hm hfull u d).2.2
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨rfl,hn⟩ := (T.extra_iff h).mp h'
      obtain ⟨h1,h2⟩ := (hs u d).mp h
      have hn' := mt hc.mpr hn
      rw [min_le_iff] at hn'
      exact ⟨rfl,h1,h2,by omega⟩
    · rintro ⟨rfl,hu,hd,hle⟩
      have h := (hs u d).mpr ⟨hu,hd⟩
      refine ⟨h,(T.extra_iff h).mpr ⟨rfl,?_⟩⟩
      rw [hc,min_le_iff]
      omega
  rw [hmem]
  by_cases h : c + height B F a ≤ zLimit B F <;> simp [h]

theorem corner_count :
    (Soc (Ini B F a) \ TrueSoc B F (Ini B F a)).ncard =
      if c + height B F a ≤ zLimit B F then 1 else 0 := by
  rw [T.corner_set hcase hW hp hm hfull]
  split <;> simp

/-- Formula (5). Use integers so the left side is an actual difference. -/
theorem gap_by_height :
    (Presentation.rho Gamma : ℤ) - 1 - Gamma.asRelativeIdeal.idealType =
    (unusedTags (Ini B F a) : ℤ) + (if c + height B F a ≤ zLimit B F then 1 else 0) := by
  have hw : (Wrap B F a).ncard = 1 := by
    have := (Set.ncard_le_one hW.finite).2 fun _ h _ h' => hW h h'
    have := (Set.ncard_pos hW.finite).2 ⟨_,hp⟩
    omega
  rw [T.gap_identity hW.finite, hfull, Set.ncard_empty,hw,T.corner_count hcase hW hp hm hfull]
  split <;> omega

/-- A strict loss of height and no unused tags characterize equality. -/
theorem equality_by_height :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma ↔
      unusedTags (Ini B F a) = 0 ∧ zLimit B F < c + height B F a := by
  have h := T.gap_by_height hcase hW hp hm hfull
  split at h <;> omega

end NSShort.Tie
