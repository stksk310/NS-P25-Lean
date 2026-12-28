import NSShort.Equality

/-!
# The two defect patterns at equality

At `t = ρ - 1` either no variable is omitted anywhere, or exactly three are,
once each.
-/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma}

theorem two_fibre_cases {d : ℕ} (h : Nat.card (FactorizationFiber B d) = 2) {u v s : Mono}
    (hu : weight B u = d) (hv : weight B v = d) (huv : u ≠ v) (hs : weight B s = d) :
    s = u ∨ s = v := by
  obtain ⟨p, q, -, hpq⟩ := Nat.card_eq_two_iff.1 h
  have key : ∀ m (hm : weight B m = d), m = p.val ∨ m = q.val := by
    intro m hm
    have : (⟨m, hm⟩ : FactorizationFiber B d) ∈ ({p, q} : Set _) := hpq ▸ Set.mem_univ _
    rcases this with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  rcases key u hu with h1 | h1 <;> rcases key v hv with h2 | h2 <;>
    rcases key s hs with h3 | h3 <;> simp_all

/-- With two-element fibres, a pivot of load one has a tie with mixed second member. -/
theorem tie_of_fibres (F : Frame) (hl : internalLoad B F.w = 1)
    (hfib : ∀ d, Betti B d → Nat.card (FactorizationFiber B d) = 2 ∧
      2 < (fiberVariables B d).card)
    {a : ℕ} (hx : Sing B F.x a) (hxw : Avoid B F.w (a * weights B F.x)) :
    ∃ b c, 0 < c ∧ Tie B F a b c := by
  classical
  obtain ⟨v, hv, hvx⟩ := hx.2.1
  have hvw := hxw v hv
  have hsx : weight B (Finsupp.single F.x a) = a * weights B F.x := weight_single B _ _
  have hne : Finsupp.single F.x a ≠ v := by
    rintro rfl; simp at hvx; have := hx.1; omega
  obtain ⟨hc2, hV⟩ := hfib _ hx.betti
  have hcases := fun s hs => two_fibre_cases (s := s) hc2 hsx hv hne hs
  have hyz : 0 < v F.y ∧ 0 < v F.z := by
    by_contra hno
    obtain ⟨k, hk⟩ : ∃ k, fiberVariables B (a * weights B F.x) ⊆ {F.x, k} := by
      have aux : ∀ k k', (∀ i, i = F.w ∨ i = F.x ∨ i = k ∨ i = k') → v k' = 0 → F.x ≠ k' →
          fiberVariables B (a * weights B F.x) ⊆ {F.x, k} := by
        intro k k' hall h0 hxk i hi
        obtain ⟨u, hu⟩ := (mem_variables B _ i).1 hi
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hall i with rfl | rfl | rfl | rfl
        · have := hxw u.val u.property; omega
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases hcases u.val u.property with h | h
          · rw [h] at hu; simp [hxk] at hu
          · rw [h] at hu; omega
      by_cases h0 : v F.z = 0
      · exact ⟨F.y, aux F.y F.z F.all h0 F.xz⟩
      · exact ⟨F.z, aux F.z F.y (fun i => by have := F.all i; tauto) (by omega) F.xy⟩
    have := (Finset.card_le_card hk).trans Finset.card_le_two
    omega
  have hvm : v = F.mk' 0 0 (v F.y) (v F.z) := by
    apply F.ext <;> simp [hvw, hvx]
  have hxm : Finsupp.single F.x a = F.mk' 0 a 0 0 := by
    apply F.ext <;> simp [F.wx.symm, F.xy, F.xz]
  have hrel : Rel (tieDir F a (v F.y) (v F.z)) (Finsupp.single F.x a) v := by
    rw [hvm, hxm]; exact ⟨1, fun i => by simp [tieDir]⟩
  refine ⟨v F.y, v F.z, hyz.2, ?_⟩
  · refine ⟨hx.1, hyz.1, ?_, ?_, nf_of_links B F.w _ ?_, hl⟩
    · have := F.weight_eq B v
      rw [hv, hvw, hvx] at this; linarith
    · rintro ⟨u, hu, h0⟩
      have := hxw u (by simpa using hu); omega
    · intro u u' huu hc ha
      have hd : weight B u = a * weights B F.x :=
        omit_unique_of_load hl (betti_of_not_conn huu hc) hx.betti ha hxw
      refine ⟨u, u', .refl B _, .refl B _, ?_⟩
      rcases hcases u hd with rfl | rfl <;> rcases hcases u' (huu.symm.trans hd) with rfl | rfl
      · exact Rel.refl _ _
      · exact hrel
      · exact hrel.symm
      · exact Rel.refl _ _

/-- With two-element fibres, no generator uses all three variables if the critical degree
of the pivot omits a variable. -/
theorem full_empty_of_fibres {F : Frame} {a b c : ℕ} (T : Tie B F a b c)
    (hfib : ∀ d, Betti B d → Nat.card (FactorizationFiber B d) = 2 ∧
      2 < (fiberVariables B d).card)
    {σ : ℕ} (hw : Sing B F.w σ) {k : Fin 4} (hkw : Avoid B k (σ * weights B F.w)) :
    FullGen (Ini B F a) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨hp, h1, h2, h3⟩
  rcases Tie.mem_minGen hp with rfl | ⟨hm, hpa⟩
  · simp at h2
  · obtain ⟨q, hq, hqw⟩ := (J_iff_tri p).1 hm.1
    have hnc : ¬ Conn B (F.tri p) q := by
      intro hc
      obtain ⟨_, _, h, -⟩ := T.wrap_form ⟨hm, hpa, q, hc, hqw⟩
      rw [h] at h1; simp at h1
    have hz : ∀ i, 0 < F.tri p i → q i = 0 := by
      intro i hi
      by_contra h0
      exact hnc (Conn.of_shared hq.symm i hi (by omega))
    have hneq : F.tri p ≠ q := by rintro rfl; simp at hqw
    have hcq := (hfib _ (betti_of_not_conn hq.symm hnc)).1
    obtain ⟨hs, hwt⟩ := sing_of_pure (F := F) hq hqw (by simp) (fun s hs hsw => by
      rcases two_fibre_cases hcq rfl hq hneq hs with rfl | rfl
      · simp at hsw
      · exact eq_single_w (hz _ (by simpa)) (hz _ (by simpa)) (hz _ (by simpa)))
    rw [hs.unique hw] at hwt
    have h0 := hkw _ hwt
    rcases F.all k with rfl | rfl | rfl | rfl
    · have := hkw (Finsupp.single F.w σ) (weight_single B _ _)
      simp at this; have := hw.1; omega
    all_goals simp at h0; omega

/-- Two variables whose critical degrees omit each other improve the bound. -/
theorem two_cycle_bound (F : Frame) (hl : internalLoad B F.w = 1)
    (hfib : ∀ d, Betti B d → Nat.card (FactorizationFiber B d) = 2 ∧
      2 < (fiberVariables B d).card)
    {a σ : ℕ} (hx : Sing B F.x a) (hw : Sing B F.w σ)
    (hxw : Avoid B F.w (a * weights B F.x)) (hwx : Avoid B F.x (σ * weights B F.w)) :
    Gamma.asRelativeIdeal.idealType + 2 ≤ Presentation.rho Gamma := by
  obtain ⟨b, c, hc, T⟩ := tie_of_fibres F hl hfib hx hxw
  have hW : Wrap B F a = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    have hz : 0 < p.2.2 := by
      obtain ⟨m, n, rfl, -⟩ := T.wrap_form hp
      simp only; omega
    obtain ⟨r, m, n, σ', -, h0, -, -, -, hs, hwt⟩ := T.wrap_sing hp hz
    obtain rfl := hw.unique hs
    have := hwx _ hwt
    simp at this; omega
  exact T.no_wrap (full_empty_of_fibres T hfib hw hwx) hW

/-- At equality the internal loads are `(0,0,0,0)` or, up to order, `(0,1,1,1)`. -/
theorem equality_loads (B : Data Gamma)
    (heq : Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma) :
    (∀ i, internalLoad B i = 0) ∨
      ∃ i, internalLoad B i = 0 ∧ ∀ j, j ≠ i → internalLoad B j = 1 := by
  classical
  obtain ⟨⟨i, hi⟩, hle, hfib, hom⟩ := equality_structure B heq
  by_contra hno
  push Not at hno
  obtain ⟨⟨x, hx⟩, hno⟩ := hno
  -- the critical degree of a variable of positive load omits another such variable
  have next : ∀ k, internalLoad B k ≠ 0 → ∃ n l, Sing B k n ∧ l ≠ k ∧
      Avoid B l (n * weights B k) ∧ internalLoad B l ≠ 0 := by
    intro k hk
    obtain ⟨n, hn⟩ := exists_sing B k
    obtain ⟨l, hl⟩ : ∃ l, l ∉ fiberVariables B (n * weights B k) := by
      by_contra h
      push Not at h
      exact hom k n hn hk (Finset.eq_univ_iff_forall.2 h)
    refine ⟨n, l, hn, ?_, ?_, fun h => not_betti_of_internalLoad_zero B l h _ hl hn.betti⟩
    · rintro rfl
      exact hl ((mem_variables B _ _).2 ⟨⟨Finsupp.single l n, weight_single B l n⟩, by
        simpa using hn.1⟩)
    · intro u hu
      by_contra h0
      exact hl ((mem_variables B _ _).2 ⟨⟨u, hu⟩, Nat.pos_of_ne_zero h0⟩)
  obtain ⟨a, w, ha, hwx, hav, hw⟩ := next x hx
  obtain ⟨σ, l, hσ, hlw, hav', hl⟩ := next w hw
  obtain ⟨j, hji, hj⟩ := hno i hi
  have hj0 : internalLoad B j = 0 := by have := hle j; omega
  have hix : i ≠ x := by rintro rfl; exact hx hi
  have hiw : i ≠ w := by rintro rfl; exact hw hi
  have hil : i ≠ l := by rintro rfl; exact hl hi
  have hjx : j ≠ x := by rintro rfl; exact hx hj0
  have hjw : j ≠ w := by rintro rfl; exact hw hj0
  have hjl : j ≠ l := by rintro rfl; exact hl hj0
  let F : Frame := ⟨w, x, i, j, hwx, hiw.symm, hjw.symm, hix.symm, hjx.symm, hji.symm⟩
  have hlx : l = x := by
    rcases F.all l with h | h | h | h
    · exact absurd h hlw
    · exact h
    · exact absurd h.symm hil
    · exact absurd h.symm hjl
  subst hlx
  have := two_cycle_bound (B := B) F (by have := hle w; simp only [F]; omega) hfib ha hσ hav hav'
  omega

/-- The defects at the four pivots in the equality case. -/
theorem equality_pattern (B : Data Gamma)
    (heq : Gamma.asRelativeIdeal.idealType + 1 = Presentation.rho Gamma) :
    (∀ i, L2B.chosenDefect (atPivot B i) = internalLoad B i) ∧
    (∀ d, Betti B d → Nat.card (FactorizationFiber B d) = 2) ∧
    ((∀ i, internalLoad B i = 0) ∨
      ∃ i, internalLoad B i = 0 ∧ ∀ j, j ≠ i → internalLoad B j = 1) :=
  ⟨equality_defect B heq, fun d hd => ((equality_structure B heq).2.2.1 d hd).1,
    equality_loads B heq⟩

end NSShort
