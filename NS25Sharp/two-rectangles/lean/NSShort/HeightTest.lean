import NSShort.FiniteTest

/-!
# The finite test using the heights alone

In TestCycle the zero-load coordinate is z. In this chapter it is y, so that
the wrap has the same orientation as on page 4. TestHeight uses only the
fibre data, the wrap count, the tag count, two intercepts and a weight equality.
-/
noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
open Tie
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame} {a b c : ℕ}

theorem wrap_swap_iff {r i j : ℕ} :
    (r,i,j) ∈ Wrap B F.swap a ↔ (r,j,i) ∈ Wrap B F a :=
  ⟨fun h => wrap_swap (F := F.swap) h, fun h => wrap_swap h⟩

theorem one_wrap_swap (h : (Wrap B F a).ncard = 1) :
    (Wrap B F.swap a).ncard = 1 := by
  obtain ⟨⟨r,i,j⟩,he⟩ := Set.ncard_eq_one.mp h
  apply Set.ncard_eq_one.mpr
  refine ⟨(r,j,i),?_⟩
  ext ⟨s,k,l⟩
  rw [wrap_swap_iff,he]
  simp [and_comm]

/-- Critical arrows x → w → z → x in the orientation of the two rectangles. -/
structure CycleFrame (B : Data Gamma) (F : Frame) (a : ℕ) : Prop where
  loads : internalLoad B F.w = 1 ∧ internalLoad B F.x = 1 ∧ internalLoad B F.y = 0 ∧
    internalLoad B F.z = 1
  fibres : ∀ d, Betti B d → Nat.card (FactorizationFiber B d) = 2 ∧
    2 < (fiberVariables B d).card
  critical : Sing B F.x a
  x_omits_w : Avoid B F.w (a * weights B F.x)
  w_omits_z : ∃ σ, Sing B F.w σ ∧ Avoid B F.z (σ * weights B F.w)
  z_omits_x : ∃ τ, Sing B F.z τ ∧ Avoid B F.x (τ * weights B F.z)
  wrap : (Wrap B F a).ncard = 1

theorem TestCycle.orient (h : TestCycle B F a) : CycleFrame B F.swap a :=
  ⟨⟨h.loads.1,h.loads.2.1,h.loads.2.2.2,h.loads.2.2.1⟩,
    h.fibres,h.critical,h.x_omits_w,h.w_omits_y,h.y_omits_x,one_wrap_swap h.wrap⟩

/-- No extra-point or type count occurs in this test. -/
def TestHeight (B : Data Gamma) (F : Frame) (a : ℕ) : Prop :=
  CycleFrame B F a ∧ ∃ b c : ℕ, 0 < b ∧ 0 < c ∧
    a * weights B F.x = b * weights B F.y + c * weights B F.z ∧
    unusedTags (Ini B F a) = 0 ∧ zLimit B F < c + height B F a

namespace CycleFrame
variable (H : CycleFrame B F a)
include H

theorem tie : ∃ b c, 0 < c ∧ Tie B F a b c :=
  tie_of_fibres F H.loads.1 H.fibres H.critical H.x_omits_w

/-- Any pair read from the indicated fibre is the same pair. -/
theorem tie_of_weight (hb : 0 < b)
    (he : a * weights B F.x = b * weights B F.y + c * weights B F.z) :
    Tie B F a b c := by
  obtain ⟨b',c',_,T⟩ := H.tie
  have hx := weight_single B F.x a
  have hy : weight B (F.tri (0,b,c)) = a * weights B F.x := by
    rw [weight_tri]; simpa using he.symm
  have hz : weight B (F.tri (0,b',c')) = a * weights B F.x := by
    rw [weight_tri]; simpa using T.heq.symm
  have hn : F.tri (0,b,c) ≠ Finsupp.single F.x a := by
    intro h
    have := DFunLike.congr_fun h F.y
    simp [F.xy] at this
    omega
  rcases two_fibre_cases (H.fibres _ H.critical.betti).1 hy hx hn hz with h|h
  · have eq := tri_injective h
    simp only [Prod.mk.injEq] at eq
    rw [← eq.2.1,← eq.2.2]
    exact T
  · have := DFunLike.congr_fun h F.y
    simp [F.xy] at this
    have := T.hb
    omega

/-- Every wrap at this pivot is y-oriented because the pivot omits z. -/
theorem orientation (T : Tie B F a b c) (hc : 0 < c) :
    (Wrap B F a).Subsingleton ∧ FullGen (Ini B F a) = ∅ ∧
      ∃ m, (0,b+m,c) ∈ Wrap B F a ∧ 0 < m := by
  obtain ⟨σ,hw,hz⟩ := H.w_omits_z
  obtain ⟨p,he⟩ := Set.ncard_eq_one.mp H.wrap
  have hp : p ∈ Wrap B F a := by simp [he]
  refine ⟨by rw [he]; exact Set.subsingleton_singleton,
    full_empty_of_fibres T H.fibres hw hz, ?_⟩
  have hz' : 0 < p.2.2 := by
    obtain ⟨i,j,rfl,_⟩ := T.wrap_form hp
    simp only; omega
  obtain ⟨r,m,n,σ',rfl,_,_,hmn,_,hs,hr⟩ := T.wrap_sing hp hz'
  rw [hs.unique hw] at hr
  have hn : n = 0 := by simpa using hz _ hr
  subst n
  exact ⟨m,hp,by omega⟩

/-- The height formula is valid on the whole cycle branch, before testing equality. -/
theorem gap (T : Tie B F a b c) (hc : 0 < c) :
    (Presentation.rho Gamma : ℤ) - 1 - Gamma.asRelativeIdeal.idealType =
    (unusedTags (Ini B F a) : ℤ) + (if c + height B F a ≤ zLimit B F then 1 else 0) := by
  obtain ⟨hW,hfull,m,hp,hm⟩ := H.orientation T hc
  exact T.gap_by_height (Or.inl hc) hW hp hm hfull

theorem height_iff_equality (T : Tie B F a b c) (hc : 0 < c) :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma ↔
      unusedTags (Ini B F a) = 0 ∧ zLimit B F < c + height B F a := by
  have h := H.gap T hc
  split at h <;> omega

theorem test_iff :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma ↔ TestHeight B F a := by
  constructor
  · intro e
    obtain ⟨b,c,hc,T⟩ := H.tie
    exact ⟨H,b,c,T.hb,hc,T.heq,(H.height_iff_equality T hc).mp e⟩
  · rintro ⟨_,b,c,hb,hc,he,h⟩
    exact (H.height_iff_equality (H.tie_of_weight hb he) hc).mpr h

end CycleFrame

/-- The previous cycle test and the height test agree after exchanging y,z. -/
theorem cycle_test_iff_height : TestCycle B F a ↔ TestHeight B F.swap a := by
  constructor
  · intro h
    exact h.orient.test_iff.mp h.equality
  · intro h
    have e := h.1.test_iff.mpr h
    have H := h.1
    have hf : ∀ d, Betti B d → Nat.card (FactorizationFiber B d) = 2 ∧
        2 < (fiberVariables B d).card := H.fibres
    obtain ⟨b,c,_,T⟩ := tie_of_fibres F H.loads.1 hf H.critical H.x_omits_w
    obtain ⟨σ,hw,hy⟩ := H.w_omits_z
    have hfull := full_empty_of_fibres T hf hw hy
    have hone : (Wrap B F a).ncard = 1 := by
      have hh := one_wrap_swap (F := F.swap) H.wrap
      rw [show F.swap.swap = F by rfl] at hh
      exact hh
    have hwf : (Wrap B F a).Finite := Set.finite_of_ncard_ne_zero (by rw [hone]; omega)
    obtain ⟨_,hn,hs⟩ := (T.equality_iff hfull hwf hone.le).mp e
    exact ⟨⟨H.loads.1,H.loads.2.1,H.loads.2.2.2,H.loads.2.2.1⟩,
      hf,H.critical,H.x_omits_w,H.w_omits_z,H.z_omits_x,hone,hn,hs⟩

/-- Section 5. At any prescribed pivot the test can use just the two heights. -/
theorem finite_height_test (B : Data Gamma) (w : Fin 4) :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma ↔
      (∃ F : Frame, F.w = w ∧ TestMono B F) ∨
        ∃ (F : Frame) (a : ℕ), F.w = w ∧ TestHeight B F a := by
  rw [finite_test B w]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨F,a,hw,h⟩
    exact ⟨F.swap,a,hw,cycle_test_iff_height.mp h⟩
  · rintro ⟨F,a,hw,h⟩
    exact ⟨F.swap,a,hw,(cycle_test_iff_height (F := F.swap) (B := B) (a := a)).mpr (by rw [show F.swap.swap = F by rfl]; exact h)⟩

end NSShort
