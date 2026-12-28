import NSShort.Mixed

/-!
# Two rectangles with a common width

We orient the wrap as y^(b+m) z^c. In the paper m is p.
The pure power z^L is the only possible obstruction after translation.
-/
noncomputable section
namespace NSShort.Tie
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame}
  {a b c m : ℕ} (T : Tie B F a b c)

/-- Height of the column above the origin of the top slice. -/
def height (B : Data Gamma) (F : Frame) (a : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ j, J B F (a-1) 0 j from
    ⟨_, J_up _ _ _ _ _ _ (Nat.zero_le _) le_rfl le_rfl J_pure_z⟩)

/-- The least L with z^L in the cut ideal. -/
def zLimit (B : Data Gamma) (F : Frame) : ℕ := by
  classical
  exact Nat.find (show ∃ j, J B F 0 0 j from ⟨_, J_pure_z⟩)

theorem height_iff (d : ℕ) : J B F (a-1) 0 d ↔ height B F a ≤ d := by
  classical
  unfold height
  exact ⟨Nat.find_min' _, fun h => J_up _ _ _ _ _ _ le_rfl le_rfl h (Nat.find_spec _)⟩

theorem zLimit_iff (d : ℕ) : J B F 0 0 d ↔ zLimit B F ≤ d := by
  classical
  unfold zLimit
  exact ⟨Nat.find_min' _, fun h => J_up _ _ _ _ _ _ le_rfl le_rfl h (Nat.find_spec _)⟩

include T

theorem height_bounds : 0 < height B F a ∧ c < zLimit B F ∧ height B F a ≤ zLimit B F := by
  have ha := T.ha
  have he := T.heq
  refine ⟨?_,?_,(height_iff _).mp (J_up _ _ _ _ _ _ (Nat.zero_le _) le_rfl le_rfl
    ((zLimit_iff _).mpr le_rfl))⟩
  · by_contra hn
    exact T.avoid (J_up (a-1) 0 0 a 0 0 (Nat.sub_le _ _) le_rfl le_rfl
      ((height_iff _).mpr (by omega)))
  · by_contra hn
    have hv : J B F 0 b c := J_up _ _ _ _ _ _ le_rfl (Nat.zero_le _) le_rfl
      ((zLimit_iff _).mpr (by omega))
    exact T.avoid (J_congr (a := 0) (b := b) (c := c) (by linarith) hv)

/-- Translation cannot create a standard point. -/
theorem transfer {u d : ℕ} (h : J B F (a-1) u d) : J B F 0 (b+u) (c+d) := by
  have he := T.heq
  exact J_congr (a := a) (b := u) (c := d) (by linarith)
    (J_up _ _ _ _ _ _ (Nat.sub_le _ _) le_rfl le_rfl h)

variable (hcase : 0 < c ∨ Pair B F.w F.z)
  (hW : (Wrap B F a).Subsingleton) (hp : (0,b+m,c) ∈ Wrap B F a) (hm : 0 < m)
include hcase hW hp hm

/-- For a point strictly inside the width, a mixed divisor forces the
height cutoff. A pure z-power forces the alternative cutoff. -/
theorem shifted_rectangle (u d : ℕ) :
    Ini B F a 0 (b+u) (c+d) ↔ m ≤ u ∨ min (height B F a) (zLimit B F - c) ≤ d := by
  have ha := T.ha
  have hc := T.height_bounds.2.1
  have hbase : J B F (a-1) m 0 := by
    obtain ⟨i,j,he,h⟩ := T.wrap_form hp
    simp only [Prod.mk.injEq] at he
    have hi : i = m := by omega
    have hj : j = 0 := by omega
    rwa [hi,hj] at h
  constructor
  · intro h
    by_cases hu : m ≤ u
    · exact Or.inl hu
    have hj : J B F 0 (b+u) (c+d) := Or.resolve_right h (by omega)
    obtain ⟨⟨r,i,j⟩,hg,hr,hi,hj'⟩ := exists_minGen_le _ _ _ hj
    simp only at hr hi hj'
    obtain rfl : r = 0 := by omega
    by_cases hi0 : i = 0
    · subst i
      have := (zLimit_iff j).mp hg.1
      omega
    have hk := (T.mixed_cancel hcase hW hp hm hg (by omega) (by omega)).2
    have := (height_iff _).mp hk
    omega
  · intro h
    left
    rcases h with hx | hz
    · exact T.transfer (J_up _ _ _ _ _ _ le_rfl hx (Nat.zero_le _) hbase)
    rcases le_total (height B F a) (zLimit B F - c) with h' | h'
    · exact T.transfer (J_up _ _ _ _ _ _ le_rfl (Nat.zero_le _) le_rfl
        ((height_iff d).mpr (by omega)))
    · exact J_up _ _ _ _ _ _ le_rfl (Nat.zero_le _) le_rfl
        ((zLimit_iff (c+d)).mpr (by omega))

variable (hfull : FullGen (Ini B F a) = ∅)
include hfull

/-- The upper slice is rectangular even if the translated rectangle is shorter. -/
theorem top_rectangle (u d : ℕ) :
    SliceIdeal B F a u d ↔ m ≤ u ∨ height B F a ≤ d := by
  rw [← T.top_ideal]
  have ha := T.ha
  constructor
  · intro h
    have hj : J B F (a-1) u d := Or.resolve_right h (by omega)
    by_cases hu : m ≤ u
    · exact Or.inl hu
    right
    obtain ⟨⟨r,i,j⟩,hg,hr,hi,hj'⟩ := exists_minGen_le _ _ _ hj
    simp only at hr hi hj'
    by_cases hi0 : 0 < i
    case neg => exact (height_iff d).mp (J_up _ _ _ _ _ _ hr (show i ≤ 0 by omega) hj' hg.1)
    have hj0 : 0 < j := by
      by_contra h0
      have hv := T.transfer (J_up _ _ _ _ _ _ hr hi (show j ≤ 0 by omega) hg.1)
      have h' := hp.1.2 0 (b+u) (c+0) le_rfl (by simp only; omega) (by simp) hv
      simp at h'
      omega
    have hr0 : r = 0 := by
      by_contra h0
      have hmin : (r,i,j) ∈ MinGen (Ini B F a) := by
        refine ⟨Or.inl hg.1, ?_⟩
        intro r' i' j' h1 h2 h3 hx
        simp only at h1 h2 h3
        exact hg.2 r' i' j' h1 h2 h3 (Or.resolve_right hx (by omega))
      have hm' : (r,i,j) ∈ FullGen (Ini B F a) := ⟨hmin,by simp; omega,hi0,hj0⟩
      rw [hfull] at hm'
      exact hm'
    subst r
    have := (height_iff _).mp (T.mixed_cancel hcase hW hp hm hg hi0 (by omega)).2
    omega
  · rintro (h|h)
    · obtain ⟨i,j,he,hg⟩ := T.wrap_form hp
      simp only [Prod.mk.injEq] at he
      exact Or.inl (J_up _ _ _ _ _ _ le_rfl (by omega) (by omega) hg)
    · exact Or.inl (J_up _ _ _ _ _ _ le_rfl (Nat.zero_le _) le_rfl ((height_iff d).mpr h))

/-- The two colon ideals, with their exact side lengths and the pure-power cutoff. -/
theorem two_rectangles (u d : ℕ) :
    (Ini B F a (a-1) u d ↔ SliceIdeal B F a u d) ∧
    (SliceIdeal B F a u d ↔ m ≤ u ∨ height B F a ≤ d) ∧
    (Ini B F a 0 (b+u) (c+d) ↔ m ≤ u ∨ min (height B F a) (zLimit B F - c) ≤ d) :=
  ⟨T.top_ideal u d, T.top_rectangle hcase hW hp hm hfull u d,
    T.shifted_rectangle hcase hW hp hm u d⟩

end NSShort.Tie
