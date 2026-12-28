import NSShort.Main
import NS25Lean.ActiveFiberObjects

/-!
# The equality case

If `t = ρ - 1`, every Betti fibre consists of two monomials, and at every variable
the chosen-base defect equals the internal load, which is at most one.
-/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma}

/-- In a two-element Betti fibre each component is a single monomial. -/
theorem two_fibre_injective {d : ℕ} (hd : Betti B d) (h : Nat.card (FactorizationFiber B d) = 2) :
    componentCount B d = 2 ∧
      Function.Injective (fun u => (fiberGraph B d).connectedComponentMk u) := by
  classical
  have hs : Function.Surjective (fun u => (fiberGraph B d).connectedComponentMk u) :=
    Quot.mk_surjective
  have hc : componentCount B d = 2 := by
    have : componentCount B d ≤ 2 := h ▸ Nat.card_le_card_of_surjective _ hs
    unfold Betti at hd; omega
  exact ⟨hc, ((Nat.bijective_iff_surjective_and_card _).2 ⟨hs, h.trans hc.symm⟩).1⟩

/-- At a variable never omitted, equality produces a full fibre of two monomials. -/
theorem full_degree (heq : Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma)
    (i : Fin 4) (hi : internalLoad B i = 0) :
    ∃ d, Betti B d ∧ Nat.card (FactorizationFiber B d) = 2 ∧ fiberVariables B d = Finset.univ ∧
      (∃ C : FiberComponent B d, componentSupport B d C = {i}) ∧
      ∀ (E : FiberComponent B d) (j : Fin 4), componentSupport B d E = {j} → i = j := by
  classical
  obtain ⟨F, rfl⟩ := exists_frame i
  have h1 := mono_type hi
  obtain ⟨p, hp⟩ : (FullGen (J B F)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.ncard_empty] at h1; omega
  obtain ⟨n, hn, hw⟩ := mono_full_exists_pure hi hp
  have hsw : weight B (Finsupp.single F.w n) = weight B (F.tri p) := by rw [weight_single, hw]
  have hfib : ∀ q, weight B q = weight B (F.tri p) → q = F.tri p ∨ q = Finsupp.single F.w n := by
    intro q hq
    by_cases h : q = F.tri p
    · exact Or.inl h
    · right
      have h2 := mono_full_opposite hi hp hq h
      have h3 : q F.w * weights B F.w = n * weights B F.w := by
        rw [← hw, ← hq]; conv_rhs => rw [h2]
        rw [weight_single]
      rw [h2, Nat.eq_of_mul_eq_mul_right (weights_positive B _) h3]
  have hne : F.tri p ≠ Finsupp.single F.w n := by
    intro h; have := DFunLike.congr_fun h F.w; simp at this; omega
  have hnc : ¬ Conn B (F.tri p) (Finsupp.single F.w n) := fun h =>
    hne (mono_isolated hi hp.1 h).symm
  refine ⟨weight B (F.tri p), betti_of_not_conn hsw.symm hnc, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_two_iff]
    refine ⟨⟨_, rfl⟩, ⟨_, hsw⟩, fun h => hne (congrArg Subtype.val h), ?_⟩
    ext q
    simp only [Set.mem_univ, iff_true]
    rcases hfib q.val q.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · ext k
    simp only [mem_variables, Finset.mem_univ, iff_true]
    rcases F.all k with rfl | rfl | rfl | rfl
    · exact ⟨⟨_, hsw⟩, by simpa⟩
    · exact ⟨⟨_, rfl⟩, by simpa using hp.2.1⟩
    · exact ⟨⟨_, rfl⟩, by simpa using hp.2.2.1⟩
    · exact ⟨⟨_, rfl⟩, by simpa using hp.2.2.2⟩
  · refine ⟨(fiberGraph B _).connectedComponentMk ⟨_, hsw⟩, ?_⟩
    ext k
    rw [mem_componentSupport, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, hk⟩
      rcases hfib u.val u.property with h | h
      · exact absurd (h ▸ (conn_iff_component u ⟨_, hsw⟩).2 hu) hnc
      · rw [h] at hk; by_contra hne; simp [Ne.symm hne] at hk
    · rintro rfl; exact ⟨_, rfl, by simpa⟩
  · intro E j hE
    obtain ⟨u, hu⟩ := E.exists_rep
    have mem : ∀ k, 0 < u.val k → k = j := fun k hk => by
      have := (mem_componentSupport B _ E k).2 ⟨u, hu, hk⟩
      rwa [hE, Finset.mem_singleton] at this
    rcases hfib u.val u.property with h | h
    · exact absurd ((mem F.x (by rw [h]; simpa using hp.2.1)).trans
        (mem F.y (by rw [h]; simpa using hp.2.2.1)).symm) F.xy
    · exact mem F.w (by rw [h]; simpa)

/-- A critical power is a component supported on its variable. -/
theorem Sing.component {i : Fin 4} {n : ℕ} (h : Sing B i n) :
    ∃ C : FiberComponent B (n * weights B i), componentSupport B _ C = {i} := by
  classical
  have hw : weight B (Finsupp.single i n) = n * weights B i := weight_single B i n
  refine ⟨(fiberGraph B _).connectedComponentMk ⟨_, hw⟩, ?_⟩
  ext k
  rw [mem_componentSupport, Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, hk⟩
    rw [h.conn_eq ((conn_iff_component ⟨_, hw⟩ u).2 hu.symm)] at hk
    by_contra hne; simp [Ne.symm hne] at hk
  · rintro rfl; exact ⟨_, rfl, by simpa using h.1⟩

/-- Structure of the equality case. -/
theorem equality_structure (B : Data Gamma)
    (heq : Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma) :
    (∃ i, internalLoad B i = 0) ∧ (∀ i, internalLoad B i ≤ 1) ∧
      (∀ d, Betti B d → Nat.card (FactorizationFiber B d) = 2 ∧ 2 < (fiberVariables B d).card) ∧
      ∀ i n, Sing B i n → internalLoad B i ≠ 0 → fiberVariables B (n * weights B i) ≠ Finset.univ := by
  classical
  let Z : Finset (Fin 4) := Finset.univ.filter fun i => internalLoad B i = 0
  have memZ : ∀ i, i ∈ Z ↔ internalLoad B i = 0 := fun i => by simp [Z]
  have hZ : ∃ i, internalLoad B i = 0 := by
    by_contra h
    push Not at h
    have := positive_bound (B := B) (fun i => Nat.pos_of_ne_zero (h i)); omega
  choose! D hDb hDc hDu hDs hDo using fun i hi => full_degree (B := B) heq i hi
  let P : Finset ℕ := Z.image D
  have hinj : Set.InjOn D Z := by
    intro i hi j hj hij
    have hi := (memZ i).1 hi
    have hj := (memZ j).1 hj
    obtain ⟨E, hE⟩ := hDs j hj
    have := hDo i hi
    rw [hij] at this
    exact this E j hE
  have hcardP : P.card = Z.card := Finset.card_image_of_injOn hinj
  have hPsub : P ⊆ bettiDegrees B := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    exact (mem_bettiDegrees B _).2 (hDb i ((memZ i).1 hi))
  let f : ℕ → ℕ := fun d => (4 - (fiberVariables B d).card) * (componentCount B d - 1)
  let l : ℕ → ℕ := fun d => singletonComponentCount B d
  have hfl : ∀ d ∈ bettiDegrees B \ P, f d ≤ l d := fun d hd =>
    local_support_partition_bound B d ((mem_bettiDegrees B d).1 (Finset.mem_sdiff.1 hd).1)
  have hfP : ∑ d ∈ P, f d = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    simp [f, hDu i ((memZ i).1 hi)]
  have hlP : P.card ≤ ∑ d ∈ P, l d := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨C, hC⟩ := hDs i ((memZ i).1 hi)
    exact L4A.singletonCount_pos_of_component B _ C (by rw [hC]; simp)
  have hl4 : ∑ d ∈ bettiDegrees B, l d ≤ 4 := singleton_sum_le_four B _ (by
    intro d hd
    have hb := (mem_bettiDegrees B d).mp hd
    exact ⟨betti_positive B d hb, hb⟩)
  have hfB : ∑ i : Fin 4, internalLoad B i = ∑ d ∈ bettiDegrees B, f d := by
    simp_rw [internalLoad_eq_sum]
    rw [Finset.sum_comm]
    simp_rw [degree_contribution_identity]; rfl
  have hsplitf := Finset.sum_sdiff (f := f) hPsub
  have hsplitl := Finset.sum_sdiff (f := l) hPsub
  have hD : ∑ i : Fin 4, (if i ∈ Z then 0 else 1) + Z.card = 4 := by
    have h1 : Z.card = ∑ i : Fin 4, (if i ∈ Z then 1 else 0) := by simp
    rw [h1, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i _ => by split_ifs <;> rfl)]
    simp
  have hBge : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (if i ∈ Z then 0 else 1) ≤ internalLoad B i := by
    intro i _
    split_ifs with h
    · exact Nat.zero_le _
    · exact Nat.pos_of_ne_zero fun h' => h ((memZ i).2 h')
  have hsumge := Finset.sum_le_sum hBge
  have hsumfl := Finset.sum_le_sum hfl
  have hB1 : ∀ i, internalLoad B i ≤ 1 := by
    intro i
    have := ((Finset.sum_eq_sum_iff_of_le hBge).1 (by omega)) i (Finset.mem_univ i)
    rw [← this]; split_ifs <;> omega
  have hloc : ∀ d ∈ bettiDegrees B \ P, f d = l d :=
    (Finset.sum_eq_sum_iff_of_le hfl).1 (by omega)
  -- away from `P` there are two components on at most two variables each
  have hshape : ∀ d, Betti B d → d ∉ P → componentCount B d = 2 ∧
      singletonComponentCount B d = 4 - (fiberVariables B d).card := by
    intro d hd hdP
    have he := hloc d (Finset.mem_sdiff.2 ⟨(mem_bettiDegrees B d).2 hd, hdP⟩)
    simp only [f, l] at he
    have hc := L4A.componentCount_le_support_card B d hd
    have hdbl := L4A.double_componentCount_le B d hd
    have hs : (fiberVariables B d).card ≤ 4 := (Finset.card_le_univ _).trans_eq (by simp)
    have hb : 2 ≤ componentCount B d := hd
    have hall := L4A.singletonCount_eq_of_count_eq_support B d hd
    generalize (fiberVariables B d).card = s at *
    interval_cases s <;> simp only [Nat.reduceSub, zero_mul, one_mul] at he <;> omega
  have hsupp : ∀ d, Betti B d → d ∉ P → ∀ C : FiberComponent B d,
      (componentSupport B d C).card = 1 ∨
        (componentSupport B d C).card = 2 ∧ 2 < (fiberVariables B d).card := by
    intro d hd hdP C
    obtain ⟨hc, hl⟩ := hshape d hd hdP
    let _ := Fintype.ofFinite (FiberComponent B d)
    have hc' : Fintype.card (FiberComponent B d) = 2 := by
      rw [← hc]; simp [componentCount, Nat.card_eq_fintype_card]
    obtain ⟨E, hE⟩ : ∃ E, E ≠ C := by
      have := (betti_iff_nontrivial B d).1 hd
      exact exists_ne C
    have huniv : (Finset.univ : Finset (FiberComponent B d)) = {C, E} := by
      symm; apply Finset.eq_univ_of_card
      rw [Finset.card_pair hE.symm, hc']
    have hsum := sum_componentSupport_card B d
    have hsum' : (componentSupport B d C).card + (componentSupport B d E).card =
        (fiberVariables B d).card := by
      rw [← hsum]
      have : ∀ g : FiberComponent B d → ℕ, ∑ C, g C = g C + g E := by
        intro g; rw [huniv, Finset.sum_pair hE.symm]
      convert (this fun C => (componentSupport B d C).card).symm
    have pC := Finset.card_pos.2 (componentSupport_nonempty B d (betti_positive B d hd) C)
    have pE := Finset.card_pos.2 (componentSupport_nonempty B d (betti_positive B d hd) E)
    have hC1 := L4A.singletonCount_pos_of_component B d C
    have hE1 := L4A.singletonCount_pos_of_component B d E
    have hs : (fiberVariables B d).card ≤ 4 := (Finset.card_le_univ _).trans_eq (by simp)
    omega
  -- a fibre on two variables cannot occur
  have hthree : ∀ d, Betti B d → 2 < (fiberVariables B d).card := by
    intro d hd
    by_cases hdP : d ∈ P
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hdP
      rw [hDu i ((memZ i).1 hi)]; simp
    · by_contra hlt
      obtain ⟨i, hi⟩ := hZ
      have hiv : i ∈ fiberVariables B d := by
        by_contra h
        exact not_betti_of_internalLoad_zero B i hi d h hd
      obtain ⟨u, hu⟩ := (mem_variables B d i).1 hiv
      have hmem : i ∈ componentSupport B d ((fiberGraph B d).connectedComponentMk u) :=
        (mem_componentSupport _ _ _ _).2 ⟨u, rfl, hu⟩
      have h1 := (hsupp d hd hdP ((fiberGraph B d).connectedComponentMk u)).resolve_right
        (fun h => hlt h.2)
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
      rw [hj, Finset.mem_singleton] at hmem
      subst hmem
      obtain ⟨C, hC⟩ := hDs i hi
      have := singleton_active_degree_unique B d (D i) (betti_positive B d hd)
        (betti_positive B _ (hDb i hi)) hd (hDb i hi) _ C i hj hC
      exact hdP (Finset.mem_image.2 ⟨i, (memZ i).2 hi, this.symm⟩)
  refine ⟨hZ, hB1, fun d hd => ⟨?_, hthree d hd⟩, fun i n hs hi hu => ?_⟩
  swap
  · obtain ⟨C, hC⟩ := hs.component
    by_cases hdP : n * weights B i ∈ P
    · obtain ⟨k, hk, he⟩ := Finset.mem_image.1 hdP
      have hk := (memZ k).1 hk
      have := hDo k hk
      rw [he] at this
      exact hi (this C i hC ▸ hk)
    · have h1 := (hshape _ hs.betti hdP).2
      have h2 := L4A.singletonCount_pos_of_component B _ C (by rw [hC]; simp)
      rw [hu] at h1; simp at h1; omega
  by_cases hdP : d ∈ P
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hdP
    exact hDc i ((memZ i).1 hi)
  · rw [← (hshape d hd hdP).1]
    refine Nat.card_congr (Equiv.ofBijective
      (fun u => (fiberGraph B d).connectedComponentMk u) ⟨?_, Quot.mk_surjective⟩)
    intro u v huv
    by_contra hne
    rcases hsupp d hd hdP ((fiberGraph B d).connectedComponentMk u) with h | ⟨h, -⟩
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
      exact hne (L4A.singleton_component_unique_rep B d _ j hj u v rfl huv.symm)
    · obtain ⟨i, j, hij, hC⟩ := Finset.card_eq_two.1 h
      obtain ⟨h1, h2, -⟩ := L4A.two_variable_component_rigidity B d _ i j hij hC u v rfl
        huv.symm hne
      have := hthree _ ((L4A.mem_purePairDegrees B _).1 h1).1
      rw [h2, Finset.card_pair hij] at this
      omega

/-- At equality the defect at every pivot is the internal load. -/
theorem equality_defect (B : Data Gamma)
    (heq : Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma) (i : Fin 4) :
    L2B.chosenDefect (atPivot B i) = internalLoad B i := by
  classical
  obtain ⟨-, -, h, -⟩ := equality_structure B heq
  rw [every_pivot_defect_formula, internalLoad_eq_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd := (mem_bettiDegrees B d).1 hd
  obtain ⟨hc, hinj⟩ := two_fibre_injective hd (h d hd).1
  by_cases hv : i ∈ fiberVariables B d
  · obtain ⟨u, hu⟩ := (mem_variables B d i).1 hv
    have he : i ∈ essentialVariables B d := by
      refine (mem_essentialVariables B d i).2 ⟨(fiberGraph B d).connectedComponentMk u, ?_⟩
      refine (mem_componentEssential B d _ i).2 fun v hv => ?_
      rw [hinj hv]; exact hu
    simp [he, hv, hc]
  · have he : i ∉ essentialVariables B d := fun he => hv (essential_subset_variables B d he)
    simp [he, hv]

/-- A chosen-base defect of at least two improves the bound to `t ≤ ρ - 2`. -/
theorem defect_two_bound (B : Data Gamma) (h : 2 ≤ L2B.chosenDefect B) :
    Gamma.asRelativeIdeal.idealType + 2 ≤ Presentation.rho Gamma := by
  have h1 := type_succ_le_rho B
  by_contra hlt
  have heq : Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma := by omega
  have h2 : L2B.chosenDefect B = internalLoad B B.pivot := equality_defect B heq B.pivot
  have := (equality_structure B heq).2.1 B.pivot
  omega

/-- Defect-two strengthening, with the hypotheses of the original development. -/
theorem p2_strong_short (M : L2B.MultiplicityBase Gamma) (hp : L2B.chosenDefect M.base = 2) :
    Gamma.asRelativeIdeal.idealType ≤ Presentation.rho Gamma - 2 := by
  have := defect_two_bound M.base (by omega); omega

/-- Defect-three strengthening, with the hypotheses of the original development. -/
theorem p3_strong_short (M : L2B.MultiplicityBase Gamma) (hp : L2B.chosenDefect M.base = 3) :
    Gamma.asRelativeIdeal.idealType ≤ Presentation.rho Gamma - 2 := by
  have := defect_two_bound M.base (by omega); omega

end NSShort
