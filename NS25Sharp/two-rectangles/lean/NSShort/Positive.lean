import NSShort.Rectangle

/-! # The positive case via the exact gap and the top slice -/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame} {a b c : ℕ}

namespace Tie
variable (T : Tie B F a b c) (hpos : ∀ i, 0 < internalLoad B i)
include T hpos

/-- If the pivot is one member of a critical pair, no wrap survives. -/
theorem bound_pair (hc : 0 < c) {j : Fin 4} (hsx : Sing B F.x a) (hj : Pair B F.w j) :
    Gamma.asRelativeIdeal.idealType + 2 ≤ Presentation.rho Gamma := by
  have hW : Wrap B F a = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    have hz : 0 < p.2.2 := by
      obtain ⟨m, n, rfl, -⟩ := T.wrap_form hp
      simp only; omega
    obtain ⟨r, m, n, σ, -, h0, -, -, -, hs, hw⟩ := T.wrap_sing hp hz
    obtain ⟨hne, σ', k, h1, h2, h3⟩ := hj
    obtain rfl := h1.unique hs
    rcases pair_fibre hpos hne h1 h2 h3 hw with h | h
    · have := DFunLike.congr_fun h F.x
      simp [F.wx] at this; omega
    · have hjx : j = F.x := by
        by_contra hne
        have := DFunLike.congr_fun h F.x
        simp [hne] at this; omega
      subst hjx
      obtain rfl := h2.unique hsx
      exact T.avoid (J_mk _ 0 0 0 hs.1 (by simpa using h3))
  exact T.no_wrap (T.full_empty hpos) hW

/-- Two critical pairs. -/
theorem bound_double (hc : c = 0) (hsx : Sing B F.x a)
    (hj : Pair B F.w F.z) :
    Gamma.asRelativeIdeal.idealType + 2 ≤ Presentation.rho Gamma := by
  subst hc
  have hpair := hj
  obtain ⟨hne, σ, k, h1, h2, h3⟩ := hj
  have hform : ∀ p ∈ Wrap B F a, ∃ m, p = (0, b + m, 0) ∧ 0 < m := by
    intro p hp
    obtain ⟨r, m, n, rfl, h0, hr, hmn, hg, -, -⟩ := T.wrap_source hp
    have hn : n = 0 := by
      by_contra hn
      obtain ⟨r', m', n', σ', he, h0', -, -, -, hs, hw⟩ := T.wrap_sing hp
        (by simp only; omega)
      obtain rfl := h1.unique hs
      rcases pair_fibre hpos hne h1 h2 h3 hw with h | h
      · have := DFunLike.congr_fun h F.x
        simp [F.wx] at this; omega
      · have := DFunLike.congr_fun h F.x
        simp [F.xz.symm] at this; omega
    subst hn
    exact ⟨m, rfl, by omega⟩
  have hW : (Wrap B F a).Subsingleton := by
    intro p hp p' hp'
    obtain ⟨m, rfl, -⟩ := hform p hp
    obtain ⟨m', rfl, -⟩ := hform p' hp'
    rcases le_total m m' with h | h
    · exact hp'.1.2 _ _ _ le_rfl (by simp only; omega) le_rfl hp.1.1
    · exact (hp.1.2 _ _ _ le_rfl (by simp only; omega) le_rfl hp'.1.1).symm
  by_cases hw : (Wrap B F a).Nonempty
  · obtain ⟨p,hp⟩ := hw
    obtain ⟨m,rfl,hm⟩ := hform p hp
    obtain ⟨hgap, hcnt⟩ := T.wrapped_gap hpos hsx (Or.inr ⟨rfl,hpair⟩) hW hp hm
    omega
  · exact T.no_wrap (T.full_empty hpos) (Set.not_nonempty_iff_eq_empty.mp hw)

theorem bound_nopair_aux (hsx : Sing B F.x a) (hc : 0 < c) (hno : ∀ i j, ¬ Pair B i j)
    {m : ℕ} (hp : (0, b + m, c) ∈ Wrap B F a) (hm : 0 < m) :
    Gamma.asRelativeIdeal.idealType + 2 ≤ Presentation.rho Gamma := by
  obtain ⟨hgap,hcnt⟩ := T.wrapped_gap hpos hsx (Or.inl ⟨hc,hno⟩)
    (T.wrap_subsingleton hpos hc) hp hm
  omega

end Tie

theorem tri_swap (p q r : ℕ) : F.swap.tri (p, q, r) = F.tri (p, r, q) := by
  apply F.ext
  · exact (tri_w (F := F.swap) _).trans (tri_w _).symm
  · exact (tri_x (F := F.swap) _).trans (tri_x (F := F) (p, r, q)).symm
  · exact (tri_z (F := F.swap) _).trans (tri_y (F := F) (p, r, q)).symm
  · exact (tri_y (F := F.swap) _).trans (tri_z (F := F) (p, r, q)).symm

theorem wrap_swap {p q r : ℕ} (h : (p, q, r) ∈ Wrap B F a) : (p, r, q) ∈ Wrap B F.swap a := by
  obtain ⟨⟨h1, h2⟩, h3, s, h4, h5⟩ := h
  refine ⟨⟨J_swap.2 h1, fun i j k hi hj hk hJ => ?_⟩, h3, s, by rwa [tri_swap], h5⟩
  have := h2 i k j hi hk hj (J_swap.1 hJ)
  simp only [Prod.mk.injEq] at this ⊢
  tauto

theorem Tie.bound_nopair (T : Tie B F a b c) (hpos : ∀ i, 0 < internalLoad B i)
    (hsx : Sing B F.x a) (hc : 0 < c) (hno : ∀ i j, ¬ Pair B i j) :
    Gamma.asRelativeIdeal.idealType + 2 ≤ Presentation.rho Gamma := by
  by_cases hW : (Wrap B F a).Nonempty
  · obtain ⟨p, hp⟩ := hW
    have hz : 0 < p.2.2 := by
      obtain ⟨m, n, rfl, -⟩ := T.wrap_form hp
      simp only; omega
    obtain ⟨r, m, n, σ, rfl, h0, hr, hmn, hg, hs, hw⟩ := T.wrap_sing hp hz
    have hzero : m = 0 ∨ n = 0 := by
      by_contra hne
      have hgw' : weight B (F.tri (r, m, n)) = weight B (Finsupp.single F.w σ) := by
        rw [hw, weight_single]
      refine small hpos hgw' (fun hc => ?_) (.refl B _) (.refl B _) (.refl B _) F.xy F.xz F.yz
        (by simpa) (by simp; omega) (by simp; omega)
      have := DFunLike.congr_fun (hs.conn_eq hc.symm) F.x
      simp [F.wx] at this; omega
    rcases hzero with rfl | rfl
    · have T' : Tie B F.swap a c b := by
        refine mk_tie hpos hsx hc ?_ ?_
        · have := T.heq; simp only [Frame.swap]; omega
        · intro u hu
          by_contra h0
          exact T.avoid ⟨u, by simpa [Frame.swap] using hu, Nat.pos_of_ne_zero h0⟩
      exact T'.bound_nopair_aux hpos hsx T.hb hno (m := n) (by simpa using wrap_swap hp) (by omega)
    · exact T.bound_nopair_aux hpos hsx hc hno (m := m) (by simpa using hp) (by omega)
  · exact T.no_wrap (T.full_empty hpos) (Set.not_nonempty_iff_eq_empty.mp hW)

/-- If every variable is omitted by some Betti degree then `t ≤ ρ - 2`. -/
theorem positive_bound (hpos : ∀ i, 0 < internalLoad B i) :
    Gamma.asRelativeIdeal.idealType + 2 ≤ Presentation.rho Gamma := by
  by_cases h : ∃ i j, Pair B i j
  · obtain ⟨i, j, hij⟩ := h
    obtain ⟨F, a, b, c, rfl, T, hsx, hc | ⟨hc, hsy⟩⟩ := exists_tie hpos i
    · exact T.bound_pair hpos hc hsx hij
    · have hz : j = F.z := by
        obtain ⟨hne, σ, n, h1, h2, h3⟩ := hij
        have hh := T.heq
        subst hc
        rcases F.all j with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · obtain rfl := h2.unique hsx
          exact absurd (J_mk _ 0 0 0 h1.1 (by simpa using h3)) T.avoid
        · obtain rfl := h2.unique hsy
          exact absurd (J_mk _ 0 0 0 h1.1 (by simpa [hh] using h3)) T.avoid
        · rfl
      subst hz
      exact T.bound_double hpos hc hsx hij
  · push Not at h
    obtain ⟨F, a, b, c, -, T, hsx, hc | ⟨rfl, hsy⟩⟩ := exists_tie hpos 0
    · exact T.bound_nopair hpos hsx hc h
    · exact absurd ⟨F.xy, a, b, hsx, hsy, by simpa using T.heq⟩ (h F.x F.y)

end NSShort
