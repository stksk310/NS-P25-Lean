import NSShort.Pattern

/-!
# The finite equality test at every pivot

All sets below are finite sets of exponent triples attached to the prescribed pivot.
`Saturated` says that every permitted tag of the staircase bound is used, stated as
equality of the counts: tagging is injective, so the two formulations agree.
-/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma}

/-- First alternative: no Betti degree omits the pivot. -/
structure TestMono (B : Data Gamma) (F : Frame) : Prop where
  load : internalLoad B F.w = 0
  full : (FullGen (J B F)).ncard = 1
  saturated : Saturated (J B F)

/-- Second alternative: two-monomial fibres, a three-cycle `x → w → y → x` of critical
degrees and omitted variables, one wrap and no extra socle monomial. -/
structure TestCycle (B : Data Gamma) (F : Frame) (a : ℕ) : Prop where
  loads : internalLoad B F.w = 1 ∧ internalLoad B F.x = 1 ∧ internalLoad B F.y = 1 ∧
    internalLoad B F.z = 0
  fibres : ∀ d, Betti B d → Nat.card (FactorizationFiber B d) = 2 ∧
    2 < (fiberVariables B d).card
  critical : Sing B F.x a
  x_omits_w : Avoid B F.w (a * weights B F.x)
  w_omits_y : ∃ σ, Sing B F.w σ ∧ Avoid B F.y (σ * weights B F.w)
  y_omits_x : ∃ τ, Sing B F.y τ ∧ Avoid B F.x (τ * weights B F.y)
  wrap : (Wrap B F a).ncard = 1
  no_extra : (Soc (Ini B F a) \ TrueSoc B F (Ini B F a)).ncard = 0
  saturated : Saturated (Ini B F a)

theorem testMono_iff {F : Frame} (h0 : internalLoad B F.w = 0) :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma ↔ TestMono B F := by
  rw [mono_equality_iff h0]
  exact ⟨fun h => ⟨h0,h.1,h.2⟩, fun h => ⟨h.full,h.saturated⟩⟩

/-- The second alternative is sufficient. -/
theorem TestCycle.equality {F : Frame} {a : ℕ} (h : TestCycle B F a) :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma := by
  obtain ⟨b, c, -, T⟩ := tie_of_fibres F h.loads.1 h.fibres h.critical h.x_omits_w
  have hWf : (Wrap B F a).Finite := Set.finite_of_ncard_ne_zero (by rw [h.wrap]; omega)
  obtain ⟨σ,hw,hy⟩ := h.w_omits_y
  have hfull := full_empty_of_fibres T h.fibres hw hy
  exact (T.equality_iff hfull hWf h.wrap.le).mpr ⟨h.wrap,h.no_extra,h.saturated⟩

/-- At equality, a pivot of positive load passes the second alternative. -/
theorem exists_testCycle (heq : Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma)
    (w : Fin 4) (hw : internalLoad B w ≠ 0) :
    ∃ (F : Frame) (a : ℕ), F.w = w ∧ TestCycle B F a := by
  classical
  obtain ⟨-, hle, hfib, hom⟩ := equality_structure B heq
  obtain ⟨i, hi, hone⟩ := (equality_loads B heq).resolve_left (fun h => hw (h w))
  -- the critical degree of `k` omits `π k`
  have next : ∀ k, k ≠ i → ∃ n l, Sing B k n ∧ l ≠ k ∧ l ≠ i ∧
      Avoid B l (n * weights B k) := by
    intro k hk
    obtain ⟨n, hn⟩ := exists_sing B k
    obtain ⟨l, hl⟩ : ∃ l, l ∉ fiberVariables B (n * weights B k) := by
      by_contra h
      push Not at h
      exact hom k n hn (by rw [hone k hk]; omega) (Finset.eq_univ_iff_forall.2 h)
    refine ⟨n, l, hn, ?_, ?_, ?_⟩
    · rintro rfl
      exact hl ((mem_variables B _ _).2 ⟨⟨Finsupp.single l n, weight_single B l n⟩, by
        simpa using hn.1⟩)
    · rintro rfl
      exact not_betti_of_internalLoad_zero B l hi _ hl hn.betti
    · intro u hu
      by_contra h0
      exact hl ((mem_variables B _ _).2 ⟨⟨u, hu⟩, Nat.pos_of_ne_zero h0⟩)
  have hwi : w ≠ i := by rintro rfl; exact hw hi
  obtain ⟨σ, l, hσ, hlw, hli, havw⟩ := next w hwi
  obtain ⟨m, hmw, hml, hmi⟩ : ∃ m : Fin 4, m ≠ w ∧ m ≠ l ∧ m ≠ i := by
    clear * -; decide +revert
  let F : Frame := ⟨w, m, l, i, hmw.symm, hlw.symm, hwi, hml, hmi, hli⟩
  obtain ⟨a, k, ha, hkm, hki, havm⟩ := next m hmi
  obtain ⟨τ, k', hτ, hkl, hki', havl⟩ := next l hli
  have hk' : k' = m := by
    rcases F.all k' with h | h | h | h
    · -- `w` and `l` would omit each other
      exfalso
      have h : k' = w := h
      subst h
      let G : Frame := ⟨k', l, m, i, hlw.symm, hmw.symm, hwi, hml.symm, hli, hmi⟩
      have := two_cycle_bound (B := B) G (hone _ hwi) hfib hτ hσ havl havw
      omega
    · exact h
    · exact absurd h hkl
    · exact absurd h hki'
  subst hk'
  have hk : k = w := by
    rcases F.all k with h | h | h | h
    · exact h
    · exact absurd h hkm
    · -- two critical powers in one fibre
      exfalso
      have h : k = l := h
      subst h
      have hd := omit_unique_of_load (hone _ hli) ha.betti hσ.betti havm havw
      obtain ⟨h2, h3⟩ := hfib _ hσ.betti
      have hsw : weight B (Finsupp.single w σ) = σ * weights B w := weight_single B _ _
      have hsm : weight B (Finsupp.single k' a) = σ * weights B w := by rw [weight_single, hd]
      have hne : Finsupp.single w σ ≠ Finsupp.single k' a := by
        intro h
        have := DFunLike.congr_fun h w
        simp [hmw] at this; have := hσ.1; omega
      have hsub : fiberVariables B (σ * weights B w) ⊆ {w, k'} := by
        intro j hj
        obtain ⟨u, hu⟩ := (mem_variables B _ j).1 hj
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases two_fibre_cases h2 hsw hsm hne u.property with h | h <;> rw [h] at hu <;>
          by_contra hno <;> push Not at hno <;> simp [Ne.symm hno.1, Ne.symm hno.2] at hu
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    · exact absurd h hki
  subst hk
  obtain ⟨b, c, hc, T⟩ := tie_of_fibres F (hone _ hwi) hfib ha havm
  have hfull : FullGen (Ini B F a) = ∅ := full_empty_of_fibres T hfib hσ havw
  have hW : (Wrap B F a).Subsingleton := by
    have hz : ∀ p ∈ Wrap B F a, 0 < p.2.2 := by
      intro p hp
      obtain ⟨m, n, rfl, -⟩ := T.wrap_form hp
      simp only; omega
    intro p hp p' hp'
    obtain ⟨r, m, n, s, rfl, h0, -, -, -, hs, hwt⟩ := T.wrap_sing hp (hz p hp)
    obtain ⟨r', m', n', s', rfl, h0', -, -, -, hs', hwt'⟩ := T.wrap_sing hp' (hz _ hp')
    obtain rfl := hs.unique hs'
    have hne : F.tri (r, m, n) ≠ Finsupp.single F.w s := by
      intro h
      have := DFunLike.congr_fun h F.x
      simp [F.wx] at this; omega
    rcases two_fibre_cases (hfib _ hs.betti).1 hwt (weight_single B _ _) hne hwt' with h | h
    · have := tri_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, rfl⟩ := this
      rfl
    · have := DFunLike.congr_fun h F.x
      simp [F.wx] at this; omega
  have hW1 := (Set.ncard_le_one hW.finite).2 fun _ h _ h' => hW h h'
  obtain ⟨hw1,hn,hsat⟩ := (T.equality_iff hfull hW.finite hW1).mp heq
  exact ⟨F, a, rfl, ⟨⟨hone _ hwi, hone _ hmi, hone _ hli, hi⟩, hfib, ha, havm,
    ⟨σ, hσ, havw⟩, ⟨τ, hτ, havl⟩, hw1, hn, hsat⟩⟩

/-- A finite list of candidate degrees at any pivot. Removing a letter from
a component missing w leaves an Apéry degree, since restoring that letter
would otherwise connect the component to w. -/
theorem betti_candidates (B : Data Gamma) (w : Fin 4) (d : ℕ) (hd : Betti B d) :
    ∃ j : Fin 4, j ≠ w ∧ ∃ s ∈ FourGeneratedBridge.aperySet Gamma.toAddSubmonoid
      (weights B w), d = s + weights B j := by
  have hnt := (betti_iff_nontrivial B d).mp hd
  obtain ⟨C,E,hne⟩ := exists_pair_ne (FiberComponent B d)
  obtain ⟨D,hD⟩ : ∃ D : FiberComponent B d, w ∉ componentSupport B d D := by
    by_cases h : w ∈ componentSupport B d C
    · exact ⟨E, fun he => hne (components_eq_of_shared_support B d C E w h he)⟩
    · exact ⟨C,h⟩
  obtain ⟨j,hj⟩ := componentSupport_nonempty B d (betti_positive B d hd) D
  have hjw : j ≠ w := by rintro rfl; exact hD hj
  obtain ⟨u,hu,huj⟩ := (mem_componentSupport B d D j).mp hj
  let s := weight B (u.val - Finsupp.single j 1)
  have hs : d = s + weights B j := u.property.symm.trans (weight_sub_single B u.val j huj).symm
  refine ⟨j,hjw,s,⟨weight_mem B _,?_⟩,hs⟩
  by_cases hlt : s < weights B w
  · exact Or.inl hlt
  right
  intro hrest
  obtain ⟨v,hv⟩ := fiber_nonempty B ⟨s - weights B w,hrest⟩
  change weight B v = s - weights B w at hv
  let q : FactorizationFiber B d :=
    ⟨v + Finsupp.single w 1 + Finsupp.single j 1, by
      rw [map_add, map_add, weight_single, weight_single, hv]
      omega⟩
  have hq : (fiberGraph B d).connectedComponentMk q = D :=
    (same_component_of_shared B d q u j (by simp [q]) huj).trans hu
  exact hD ((mem_componentSupport B d D w).mpr ⟨q,hq,by simp [q]⟩)

/-- **Finite test.** At any prescribed pivot, equality holds exactly when one of the two
alternatives does. -/
theorem finite_test (B : Data Gamma) (w : Fin 4) :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma ↔
      (∃ F : Frame, F.w = w ∧ TestMono B F) ∨
        ∃ (F : Frame) (a : ℕ), F.w = w ∧ TestCycle B F a := by
  constructor
  · intro heq
    by_cases h0 : internalLoad B w = 0
    · obtain ⟨F, rfl⟩ := exists_frame w
      exact Or.inl ⟨F, rfl, (testMono_iff h0).1 heq⟩
    · exact Or.inr (exists_testCycle heq w h0)
  · rintro (⟨F, -, h⟩ | ⟨F, a, -, h⟩)
    · exact (testMono_iff h.load).2 h
    · exact h.equality

/-- If the pivot may be chosen, the first alternative alone decides equality. -/
theorem finite_test_exists (B : Data Gamma) :
    Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma ↔
      ∃ F : Frame, TestMono B F := by
  constructor
  · intro heq
    obtain ⟨⟨i, hi⟩, -⟩ := equality_structure B heq
    obtain ⟨F, rfl⟩ := exists_frame i
    exact ⟨F, (testMono_iff hi).1 heq⟩
  · rintro ⟨F, h⟩
    exact (testMono_iff h.load).2 h

end NSShort
