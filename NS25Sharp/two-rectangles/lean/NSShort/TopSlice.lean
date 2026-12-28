import NSShort.Extra
import NSShort.Gap

/-!
# The top slice and the surviving wrap

The section ideal A is the projection of the generators other than the
leading power and the wraps. The two rectangles will be compared in TwoRectangles.lean.
-/
noncomputable section
namespace NSShort.Tie
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame}
  {a b c : ℕ} (T : Tie B F a b c)
/-- A = (u_j), expressed by divisibility of exponent pairs. -/
def SliceIdeal (B : Data Gamma) (F : Frame) (a : ℕ) (u v : ℕ) : Prop :=
  ∃ r i j, (r,i,j) ∈ MinGen (J B F) ∧ r < a ∧ (r,i,j) ∉ Wrap B F a ∧ i ≤ u ∧ j ≤ v

/-- The socle of the two-variable quotient S/A. -/
def Corners (B : Data Gamma) (F : Frame) (a : ℕ) : Set (ℕ × ℕ) :=
  {s | ¬ SliceIdeal B F a s.1 s.2 ∧ SliceIdeal B F a (s.1 + 1) s.2 ∧
    SliceIdeal B F a s.1 (s.2 + 1)}

include T

/-- The top slice of I is A, whether or not a wrap survives. -/
theorem top_ideal (u v : ℕ) :
    Ini B F a (a-1) u v ↔ SliceIdeal B F a u v := by
  have ha := T.ha
  constructor
  · intro h
    obtain ⟨⟨r,i,j⟩, hg, hr, hi, hj⟩ :=
      exists_minGen_le _ _ _ (show J B F (a-1) u v from Or.resolve_right h (by omega))
    simp only at hr hi hj
    by_cases hw : (r,i,j) ∈ Wrap B F a
    · obtain ⟨r',m,n,he,-,hlt,-,hsrc,hav,-⟩ := T.wrap_source hw
      simp only [Prod.mk.injEq] at he
      refine ⟨r',m,n,hsrc,hlt,?_,by omega,by omega⟩
      rintro ⟨-, -, q, hc, hqw⟩
      have := hav q hc
      omega
    · exact ⟨r,i,j,hg,by omega,hw,hi,hj⟩
  · rintro ⟨r,i,j,hg,hr,-,hi,hj⟩
    exact Or.inl (J_up r i j (a-1) u v (by omega) hi hj hg.1)

/-- Every extra socle point is on top. This direction needs no positivity. -/
theorem extra_iff {r u v : ℕ} (h : (r,u,v) ∈ Soc (Ini B F a)) :
    (r,u,v) ∉ TrueSoc B F (Ini B F a) ↔
      r = a - 1 ∧ ¬ Ini B F a 0 (b+u) (c+v) := by
  have ha := T.ha
  have he := T.heq
  have hr : r < a := not_le.mp (fun hle => h.1 (Or.inr hle))
  have hy : J B F r (u+1) v := Or.resolve_right h.2.2.1 (not_le.mpr hr)
  have hz : J B F r u (v+1) := Or.resolve_right h.2.2.2 (not_le.mpr hr)
  constructor
  · intro hn
    have hx : ¬ J B F (r+1) u v := fun h' => hn ⟨h,h',hy,hz⟩
    have : a ≤ r+1 := Or.resolve_left h.2.1 hx
    refine ⟨by omega, ?_⟩
    have har : r+1 = a := by omega
    rw [har] at hx
    intro hv
    exact hx (J_congr (a := 0) (b := b+u) (c := c+v) (by linarith)
      (Or.resolve_right hv (by omega)))
  · rintro ⟨rfl,hn⟩ ⟨-,hx,-⟩
    change J B F (a-1+1) u v at hx
    rw [Nat.sub_add_cancel ha] at hx
    exact hn (Or.inl (J_congr (a := a) (b := u) (c := v) (by linarith) hx))

/-- Corners in S/A are precisely the maximal standard points at height a−1. -/
theorem corner_iff (u v : ℕ) :
    (u,v) ∈ Corners B F a ↔ (a-1,u,v) ∈ Soc (Ini B F a) := by
  have ha := T.ha
  change (¬ SliceIdeal B F a u v ∧ SliceIdeal B F a (u+1) v ∧ SliceIdeal B F a u (v+1)) ↔ _
  rw [← T.top_ideal, ← T.top_ideal, ← T.top_ideal]
  exact ⟨fun h => ⟨h.1,Or.inr (show a ≤ a-1+1 by omega),h.2⟩,
    fun h => ⟨h.1,h.2.2⟩⟩

end NSShort.Tie
