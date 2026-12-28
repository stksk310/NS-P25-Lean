import NSShort.Binomial

/-!
# Exact counts

The type equals the number of true socle points, and components avoiding the pivot
are represented exactly by minimal elements.  These are the converse inequalities
needed for the finite equality test.
-/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame} {a b c : ℕ}

theorem pf_finite (B : Data Gamma) :
    Finite {f // FourGeneratedBridge.IsPseudoFrobeniusInt Gamma.toAddSubmonoid f} := by
  obtain ⟨N, hN⟩ := Gamma.exists_conductor
  refine Set.Finite.subset (Set.finite_Icc (-(weights B 0 : ℤ)) N) ?_
  rintro f ⟨hf, hadd⟩
  obtain ⟨d, -, hd⟩ := hadd _ (B.family 0).property (weights_positive B 0).ne'
  have hd : f + (weights B 0 : ℤ) = d := hd
  refine ⟨by omega, ?_⟩
  by_contra hlt
  exact hf ⟨f.toNat, hN _ (by omega), by omega⟩

/-- True socle points with distinct weights give distinct pseudo-Frobenius numbers. -/
theorem type_ge (B : Data Gamma) (F : Frame) (I : ℕ → ℕ → ℕ → Prop)
    (hJI : ∀ a b c, J B F a b c → I a b c)
    (huniq : ∀ p p' : Triple, ¬ I p.1 p.2.1 p.2.2 → ¬ I p'.1 p'.2.1 p'.2.2 →
      weight B (F.tri p) = weight B (F.tri p') → p = p') :
    (TrueSoc B F I).ncard ≤ Gamma.asRelativeIdeal.idealType := by
  rw [← FourGeneratedBridge.natCard_pseudoFrobeniusInt_eq_idealType, ← Nat.card_coe_set_eq]
  have := pf_finite B
  have drop : ∀ u : Mono, 0 < u F.w →
      ∃ d ∈ Gamma.toAddSubmonoid, d + weights B F.w = weight B u := fun u hu =>
    ⟨_, weight_mem B _, weight_sub_single B u F.w hu⟩
  have key : ∀ p ∈ TrueSoc B F I, FourGeneratedBridge.IsPseudoFrobeniusInt Gamma.toAddSubmonoid
      ((weight B (F.tri p) : ℤ) - weights B F.w) := by
    rintro p ⟨⟨hnI, -⟩, h1, h2, h3⟩
    constructor
    · rintro ⟨d, hd, he⟩
      obtain ⟨u, hu⟩ := fiber_nonempty B ⟨d, hd⟩
      simp only at hu
      refine hnI (hJI _ _ _ ((J_iff_tri p).2 ⟨u + Finsupp.single F.w 1, ?_, by simp⟩))
      rw [map_add, weight_single]; omega
    · intro g hg hg0
      obtain ⟨v, hv⟩ := fiber_nonempty B ⟨g, hg⟩
      simp only at hv
      obtain ⟨i, hi⟩ : ∃ i, 0 < v i := by
        by_contra h
        push Not at h
        have : v = 0 := by ext i; have := h i; simpa using this
        rw [this, map_zero] at hv; exact hg0 hv.symm
      have hrest := weight_sub_single B v i hi
      have hstep : ∃ d ∈ Gamma.toAddSubmonoid,
          d + weights B F.w = weight B (F.tri p) + weights B i := by
        have hw := weight_tri (B := B) (F := F) p
        rcases F.all i with rfl | rfl | rfl | rfl
        · exact ⟨_, weight_mem B _, rfl⟩
        · obtain ⟨u, hu, h0⟩ := h1
          obtain ⟨d, hd, he⟩ := drop u h0
          exact ⟨d, hd, by rw [he, hu, hw]; ring⟩
        · obtain ⟨u, hu, h0⟩ := h2
          obtain ⟨d, hd, he⟩ := drop u h0
          exact ⟨d, hd, by rw [he, hu, hw]; ring⟩
        · obtain ⟨u, hu, h0⟩ := h3
          obtain ⟨d, hd, he⟩ := drop u h0
          exact ⟨d, hd, by rw [he, hu, hw]; ring⟩
      obtain ⟨d, hd, he⟩ := hstep
      exact ⟨d + weight B (v - Finsupp.single i 1),
        Gamma.toAddSubmonoid.add_mem hd (weight_mem B _), by push_cast; omega⟩
  refine Nat.card_le_card_of_injective (fun p : TrueSoc B F I => ⟨_, key p.1 p.2⟩) ?_
  intro p p' h
  have h := congrArg Subtype.val h
  simp only at h
  exact Subtype.ext (huniq _ _ p.2.1.1 p'.2.1.1 (by omega))

/-- Components avoiding `w` are all represented as soon as `S` meets each of them. -/
theorem count_ge (B : Data Gamma) (w : Fin 4) (S : Set Mono) (hfin : S.Finite)
    (hS : ∀ u q, weight B q = weight B u → 0 < q w → (∀ s, Conn B u s → s w = 0) →
      ∃ s ∈ S, Conn B u s) :
    Presentation.rho Gamma ≤ S.ncard + internalLoad B w := by
  classical
  rw [Set.ncard_eq_toFinset_card S hfin, rho_eq_betti_sum B, internalLoad_eq_sum]
  have hfib : ∑ d ∈ bettiDegrees B, (hfin.toFinset.filter fun u => weight B u = d).card ≤
      hfin.toFinset.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun d _ => Finset.filter_subset _ _)
    · intro d _ e _ hde
      refine Finset.disjoint_left.2 fun u hu hu' => hde ?_
      exact (Finset.mem_filter.1 hu).2.symm.trans (Finset.mem_filter.1 hu').2
  refine le_trans ?_ (Nat.add_le_add_right hfib _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  let _ := Fintype.ofFinite (FiberComponent B d)
  have hcc : componentCount B d = Fintype.card (FiberComponent B d) := by
    simp [componentCount, Nat.card_eq_fintype_card]
  by_cases hv : w ∈ fiberVariables B d
  · obtain ⟨q, hq⟩ := (mem_variables B d w).1 hv
    let f : Mono → FiberComponent B d := fun u =>
      if h : weight B u = d then (fiberGraph B d).connectedComponentMk ⟨u, h⟩
      else (fiberGraph B d).connectedComponentMk q
    have hle : (Finset.univ.erase ((fiberGraph B d).connectedComponentMk q)).card ≤
        (hfin.toFinset.filter fun u => weight B u = d).card := by
      refine Finset.card_le_card_of_surjOn f ?_
      intro C hC
      have hC := (Finset.mem_erase.1 (Finset.mem_coe.1 hC)).1
      obtain ⟨u, rfl⟩ := C.exists_rep
      have hav : ∀ s, Conn B u.val s → s w = 0 := by
        intro s hs
        by_contra h0
        refine hC ((conn_iff_component u q).1 (hs.trans ?_))
        exact Conn.of_shared (hs.weight_eq.symm.trans (u.property.trans q.property.symm)) w
          (by omega) hq
      obtain ⟨s, hs, hus⟩ := hS u.val q.val (q.property.trans u.property.symm) hq hav
      have hsd : weight B s = d := hus.weight_eq.symm.trans u.property
      refine ⟨s, by simpa using ⟨hs, hsd⟩, ?_⟩
      simp only [f, dite_eq_left hsd]
      exact ((conn_iff_component u ⟨s, hsd⟩).1 hus).symm
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← hcc] at hle
    omega
  · rw [ite_eq_left hv]; omega

/-- Every member of a component avoiding the pivot, in a fibre meeting the pivot, is a
minimal element of `J`. -/
theorem minGen_of_avoid {u q : Mono} (hq : weight B q = weight B u) (hqw : 0 < q F.w)
    (hav : ∀ s, Conn B u s → s F.w = 0) :
    ∃ p ∈ MinGen (J B F), F.tri p = u := by
  have hu := eq_tri (hav u (.refl B _))
  obtain ⟨p, hp, h1, h2, h3⟩ := exists_minGen_le (I := J B F) (u F.x) (u F.y) (u F.z)
    ((J_iff_tri (B := B) (F := F) (u F.x, u F.y, u F.z)).2 ⟨q, by rw [← hu, hq], hqw⟩)
  refine ⟨p, hp, ?_⟩
  by_contra hne
  obtain ⟨s, hs, hsw⟩ := (J_iff_tri p).1 hp.1
  obtain ⟨r, hr⟩ : ∃ r : Mono, r = F.mk' 0 (u F.x - p.1) (u F.y - p.2.1) (u F.z - p.2.2) :=
    ⟨_, rfl⟩
  have hur : u = F.tri p + r := by
    rw [hr]
    apply F.ext <;> simp [hav u (.refl B _)] <;> omega
  obtain ⟨i, hi⟩ : ∃ i, 0 < r i := by
    by_contra h
    push Not at h
    apply hne
    have : r = 0 := by ext i; have := h i; simpa using this
    rw [hur, this, add_zero]
  have := hav (s + r) (Conn.of_shared (by rw [map_add, hs, ← map_add, ← hur]) i
    (by rw [hur]; simp; omega) (by simp; omega))
  simp at this; omega

/-- With a monomial pivot, `J` has exactly `ρ` minimal elements. -/
theorem mono_minGen (h0 : internalLoad B F.w = 0) (hfin : (MinGen (J B F)).Finite) :
    Presentation.rho Gamma ≤ (MinGen (J B F)).ncard := by
  have := count_ge B F.w (F.tri '' MinGen (J B F)) (hfin.image _) (by
    intro u q hq hqw hav
    obtain ⟨p, hp, rfl⟩ := minGen_of_avoid hq hqw hav
    exact ⟨_, ⟨p, hp, rfl⟩, .refl B _⟩)
  rwa [Set.ncard_image_of_injective _ tri_injective, h0, add_zero] at this

/-- Minimize the x-exponent inside a component avoiding w. If x^a divides
this representative, the residual factor connects it to its reduction. -/
theorem Tie.representative (T : Tie B F a b c) {u q : Mono}
    (hq : weight B q = weight B u) (hqw : 0 < q F.w)
    (hav : ∀ s, Conn B u s → s F.w = 0) :
    ∃ s, Conn B u s ∧ s F.x < a := by
  classical
  have hex : ∃ n, ∃ s, Conn B u s ∧ s F.x = n := ⟨_, u, .refl B u, rfl⟩
  obtain ⟨s, hs, hxs⟩ := Nat.find_spec hex
  refine ⟨s, hs, ?_⟩
  by_contra hge
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (not_lt.1 hge)
  have hw := hav s hs
  let z' := F.tri (k, b + s F.y, c + s F.z)
  have he : weight B s = weight B z' := by
    have := T.heq
    have e := F.weight_eq B s
    rw [hw,hk] at e
    simp only [z',weight_tri]
    linarith
  have step : Conn B s z' := by
    have ha := T.ha
    by_cases hx : 0 < k
    · exact Conn.of_shared he F.x (by omega) (by simpa [z'])
    by_cases hy : 0 < s F.y
    · exact Conn.of_shared he F.y hy (by simp [z']; omega)
    by_cases hz : 0 < s F.z
    · exact Conn.of_shared he F.z hz (by simp [z']; omega)
    exfalso
    refine T.avoid ⟨q, hq.trans (hs.weight_eq.trans ?_), hqw⟩
    rw [F.weight_eq, hw, hk, Nat.eq_zero_of_not_pos hx, Nat.eq_zero_of_not_pos hy,
      Nat.eq_zero_of_not_pos hz]
    simp
  have hmin : Nat.find hex ≤ k :=
    Nat.find_min' hex ⟨z', hs.trans step, by simp [z']⟩
  have := T.ha
  omega

/-- The reverse inequality for μ(I), with no restriction on fibre size. -/
theorem Tie.minGen_ge (T : Tie B F a b c)
    (hfin : (MinGen (Ini B F a)).Finite) :
    Presentation.rho Gamma + (Wrap B F a).ncard ≤ (MinGen (Ini B F a)).ncard := by
  let S : Set Triple := {p | p ∈ MinGen (J B F) ∧ p.1 < a ∧ p ∉ Wrap B F a}
  have lift : ∀ p ∈ MinGen (J B F), p.1 < a → p ∈ MinGen (Ini B F a) := fun p hp h =>
    ⟨Or.inl hp.1, fun i j k h1 h2 h3 hI => hp.2 i j k h1 h2 h3
      (hI.resolve_right (by omega))⟩
  have hSsub : S ⊆ MinGen (Ini B F a) := fun p hp => lift p hp.1 hp.2.1
  have hWsub : Wrap B F a ⊆ MinGen (Ini B F a) := fun p hp => lift p hp.1 hp.2.1
  have hx : (a, 0, 0) ∈ MinGen (Ini B F a) := by
    refine ⟨Or.inr le_rfl, fun i j k h1 h2 h3 hI => ?_⟩
    simp only at h1 h2 h3
    rcases hI with h | h
    · exact absurd (J_up _ _ _ _ _ _ h1 h2 h3 h) T.avoid
    · simp only [Prod.mk.injEq]; omega
  have hcount := count_ge B F.w (F.tri '' S) ((hfin.subset hSsub).image _) (by
    intro u q hq hqw hav
    obtain ⟨s, hs, hsa⟩ := T.representative hq hqw hav
    obtain ⟨p, hp, rfl⟩ := minGen_of_avoid (hq.trans hs.weight_eq) hqw
      (fun v hv => hav v (hs.trans hv))
    refine ⟨_, ⟨p, ⟨hp, by simpa using hsa, ?_⟩, rfl⟩, hs⟩
    rintro ⟨-, -, v, hv, hsw⟩
    have := hav v (hs.trans hv)
    omega)
  rw [Set.ncard_image_of_injective _ tri_injective, T.load] at hcount
  have hdis : Disjoint S (Wrap B F a) := Set.disjoint_left.2 fun p hp => hp.2.2
  have hnot : (a, 0, 0) ∉ S ∪ Wrap B F a := by
    rintro (h | h)
    · exact lt_irrefl _ h.2.1
    · exact lt_irrefl _ h.2.1
  have hsub : insert (a, 0, 0) (S ∪ Wrap B F a) ⊆ MinGen (Ini B F a) :=
    Set.insert_subset hx (Set.union_subset hSsub hWsub)
  have hU := (hfin.subset hSsub).union (hfin.subset hWsub)
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_insert_of_notMem hnot hU,
    Set.ncard_union_eq hdis (hfin.subset hSsub) (hfin.subset hWsub)] at this
  omega

theorem mono_counts {F : Frame} (h0 : internalLoad B F.w = 0) :
    (MinGen (J B F)).Finite ∧ (Soc (J B F)).Finite ∧
      (MinGen (J B F)).ncard = Presentation.rho Gamma ∧
      (Soc (J B F)).ncard + 2 ≤ (MinGen (J B F)).ncard + (FullGen (J B F)).ncard ∧
      Gamma.asRelativeIdeal.idealType = (Soc (J B F)).ncard := by
  obtain ⟨hfin, hcount⟩ := triple_count (B := B) (F := F) (MinGen (J B F)) (fun p hp => hp.1)
    (fun p hp q hq => by rw [mono_isolated h0 hp hq]; simp)
    (fun p hp p' _ hc => (tri_injective (mono_isolated h0 hp hc)).symm)
  obtain ⟨hs, hle⟩ := staircase_bound (J_up (B := B) (F := F)) J_zero ⟨_, J_pure_y⟩
    ⟨_, J_pure_z⟩ hfin
  have hT : TrueSoc B F (J B F) = Soc (J B F) :=
    Set.Subset.antisymm (fun p hp => hp.1) fun p hp => ⟨hp, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  have h1 := type_le B F (J B F) (fun _ _ _ h => h) (fun a b c h => ⟨a, b, c, rfl, h⟩) hs
  have h2 := type_ge B F (J B F) (fun _ _ _ h => h) (fun p p' hp _ hw =>
    tri_injective (rel_zero (mono_nf h0 _ _ hw (not_J_iff_avoid.1 hp))))
  rw [hT] at h1 h2
  exact ⟨hfin, hs, le_antisymm (by omega) (mono_minGen h0 hfin), hle, le_antisymm h1 h2⟩

end NSShort
