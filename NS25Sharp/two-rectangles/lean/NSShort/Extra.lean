import NSShort.Shapes

/-!
# Critical fibres and the opposite component

A surviving wrap restricts which variables may occur across a fibre.
-/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame} {a b c : ℕ}

/-- The link between the critical power and its partner gives the tie data. -/
theorem mk_tie (hpos : ∀ i, 0 < internalLoad B i) (hs : Sing B F.x a) (hb : 0 < b)
    (heq : a * weights B F.x = b * weights B F.y + c * weights B F.z)
    (hav : Avoid B F.w (a * weights B F.x)) : Tie B F a b c := by
  have hxa : F.mk' 0 a 0 0 = Finsupp.single F.x a := by
    apply F.ext <;> simp [F.wx.symm, F.xy, F.xz]
  have hw1 : weight B (F.mk' 0 a 0 0) = a * weights B F.x := by simp [F.weight_mk]
  have hw2 : weight B (F.mk' 0 0 b c) = a * weights B F.x := by simp [F.weight_mk, heq]
  have hn : ¬ Conn B (F.mk' 0 a 0 0) (F.mk' 0 0 b c) := by
    intro hc
    rw [hxa] at hc
    have := DFunLike.congr_fun (hs.conn_eq hc) F.y
    simp [F.xy] at this; omega
  have hrel : Rel (tieDir F a b c) (F.mk' 0 a 0 0) (F.mk' 0 0 b c) :=
    ⟨1, fun i => by simp [tieDir]⟩
  refine ⟨hs.1, hb, heq, ?_, nf_of_links B F.w _ ?_, L4A.positive_load_eq_one B hpos _⟩
  · rintro ⟨u, hu, h0⟩
    have := hav u (by simpa using hu); omega
  · intro u v huv hc ha
    have hd : weight B u = a * weights B F.x :=
      omit_unique hpos (betti_of_not_conn huv hc) hs.betti ha hav
    rcases two_components hpos (s := u) (hw1.trans hw2.symm) (hw1.trans hd.symm) hn with h | h <;>
    rcases two_components hpos (s := v) (hw1.trans hw2.symm) (hw1.trans (hd.symm.trans huv)) hn
      with h' | h'
    · exact absurd (h.symm.trans h') hc
    · exact ⟨_, _, h.symm, h'.symm, hrel⟩
    · exact ⟨_, _, h.symm, h'.symm, hrel.symm⟩
    · exact absurd (h.symm.trans h') hc

/-- Every pivot has a tie, whose second member is mixed or critical. -/
theorem exists_tie (hpos : ∀ i, 0 < internalLoad B i) (w : Fin 4) :
    ∃ (F : Frame) (a b c : ℕ), F.w = w ∧ Tie B F a b c ∧ Sing B F.x a ∧
      (0 < c ∨ c = 0 ∧ Sing B F.y b) := by
  classical
  obtain ⟨d, hd, hdw⟩ : ∃ d, Betti B d ∧ w ∉ fiberVariables B d := by
    by_contra hno
    push Not at hno
    have := hpos w
    rw [internalLoad_eq_sum, Finset.sum_eq_zero] at this
    · omega
    · intro d hd
      rw [mem_bettiDegrees] at hd
      exact ite_eq_right (not_not.2 (hno d hd))
  have hav : Avoid B w d := by
    intro u hu
    by_contra h0
    exact hdw ((mem_variables B d w).2 ⟨⟨u, hu⟩, Nat.pos_of_ne_zero h0⟩)
  have hcard : (fiberVariables B d).card ≤ 3 := by
    have : fiberVariables B d ⊆ Finset.univ.erase w := fun i hi =>
      Finset.mem_erase.2 ⟨by rintro rfl; exact hdw hi, Finset.mem_univ _⟩
    simpa using Finset.card_le_card this
  obtain ⟨C, i, hC⟩ : ∃ (C : FiberComponent B d) (i : Fin 4), componentSupport B d C = {i} := by
    obtain ⟨C, E, -, -, -, -, -, -, h⟩ := L4A.equality_support_classification B hpos d hd
    rcases h with ⟨-, -, h, -⟩ | ⟨-, -, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩
    · exact ⟨C, Finset.card_eq_one.1 h⟩
    · exact ⟨C, Finset.card_eq_one.1 h⟩
    · exact ⟨E, Finset.card_eq_one.1 h⟩
    · omega
  obtain ⟨n, hn⟩ := exists_sing B i
  have hdn : d = n * weights B i := by
    obtain ⟨u, hu⟩ := C.exists_rep
    have hu' : (fiberGraph B d).connectedComponentMk u = C := hu
    have hsu := fiber_eq_single_of_componentSupport B d C i hC u hu'
    have hwu := u.property
    rw [hsu, weight_single] at hwu
    have hd0 := betti_positive B d hd
    have hs : Sing B i (u.val i) := by
      refine ⟨Nat.pos_of_ne_zero fun h => by rw [h] at hwu; omega, ?_, ?_⟩
      · obtain ⟨E, hE⟩ : ∃ E, E ≠ C := by
          have := (betti_iff_nontrivial B d).1 hd
          exact exists_ne C
        obtain ⟨v, hv⟩ := E.exists_rep
        refine ⟨v.val, v.property.trans hwu.symm, ?_⟩
        by_contra h0
        apply hE
        rw [← hv, ← hu']
        exact same_component_of_shared B d v u i (by omega)
          (Nat.pos_of_ne_zero fun h => by rw [h] at hwu; omega)
      · intro q hq
        by_cases h0 : q i = 0
        · exact Or.inl h0
        · right
          have hc := same_component_of_shared B d ⟨q, hq.trans hwu⟩ u i (Nat.pos_of_ne_zero h0)
            (Nat.pos_of_ne_zero fun h => by rw [h] at hwu; omega)
          have := L4A.singleton_component_unique_rep B d C i hC ⟨q, hq.trans hwu⟩ u
            (hc.trans hu') hu'
          exact (congrArg Subtype.val this).trans hsu
    rw [hn.unique hs, hwu]
  subst hdn
  have hwi : w ≠ i := by
    rintro rfl
    have := hav (Finsupp.single w n) (by rw [weight_single])
    simp at this; have := hn.1; omega
  rcases hn.faces with ⟨v, j, k, hv, hjk, hj, hk⟩ | ⟨j, hij, m', m, h1, h2, h3⟩
  · have hvw := hav v hv
    have hvi : v i = 0 := by
      rcases hn.2.2 v hv with h | h
      · exact h
      · rw [h] at hj hk
        exfalso; apply hjk
        by_cases h1 : i = j
        · by_cases h2 : i = k
          · exact h1.symm.trans h2
          · simp [h2] at hk
        · simp [h1] at hj
    let F : Frame := ⟨w, i, j, k, hwi, by rintro rfl; omega, by rintro rfl; omega,
      by rintro rfl; omega, by rintro rfl; omega, hjk⟩
    refine ⟨F, n, v j, v k, rfl, mk_tie hpos hn hj ?_ hav, hn, Or.inl hk⟩
    have := F.weight_eq B v
    simp only [F] at this ⊢
    rw [hv, hvw, hvi] at this
    linarith
  · obtain rfl := h1.unique hn
    have hwj : w ≠ j := by
      rintro rfl
      have := hav (Finsupp.single w m) (by rw [weight_single, h3])
      simp at this; have := h2.1; omega
    obtain ⟨k, k1, k2, k3⟩ : ∃ k : Fin 4, w ≠ k ∧ i ≠ k ∧ j ≠ k := by
      clear * -; decide +revert
    exact ⟨⟨w, i, j, k, hwi, hwj, k1, hij, k2, k3⟩, m', m, 0, rfl,
      mk_tie hpos hn h2.1 (by simpa using h3) hav, hn, Or.inr ⟨rfl, h2⟩⟩

namespace Tie
variable (T : Tie B F a b c)
include T

/-- With small supports, the initial ideal has no three-variable generator. -/
theorem full_empty (hpos : ∀ i, 0 < internalLoad B i) : FullGen (Ini B F a) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨hp, h1, h2, h3⟩
  rcases mem_minGen hp with rfl | ⟨hm, hpa⟩
  · simp at h2
  · obtain ⟨q, hq, hqw⟩ := (J_iff_tri p).1 hm.1
    refine small hpos hq.symm (fun hc => ?_) (.refl B _) (.refl B _) (.refl B _) F.xy F.xz F.yz
      (by simpa) (by simpa) (by simpa)
    obtain ⟨_, _, h, -⟩ := T.wrap_form ⟨hm, hpa, q, hc, hqw⟩
    rw [h] at h1; simp at h1

end Tie

theorem eq_single_w {q : Mono} (hx : q F.x = 0) (hy : q F.y = 0) (hz : q F.z = 0) :
    q = Finsupp.single F.w (q F.w) := by
  apply F.ext <;> simp [hx, hy, hz, F.wx, F.wy, F.wz]

/-- If every factorization in a fibre using `w` is a pure power, that power is critical. -/
theorem sing_of_pure {u q : Mono} (hq : weight B q = weight B u) (hqw : 0 < q F.w)
    (hu : u F.w = 0) (h : ∀ s, weight B s = weight B u → 0 < s F.w →
      s = Finsupp.single F.w (s F.w)) :
    Sing B F.w (q F.w) ∧ weight B u = q F.w * weights B F.w := by
  have hwq : weight B q = q F.w * weights B F.w := by
    conv_lhs => rw [h q hq hqw]
    rw [weight_single]
  refine ⟨⟨hqw, ⟨u, hq.symm.trans hwq, hu⟩, fun s hs => ?_⟩, hq.symm.trans hwq⟩
  by_cases h0 : s F.w = 0
  · exact Or.inl h0
  · right
    have h1 := h s (by rw [hs, ← hwq, hq]) (by omega)
    have h2 : s F.w * weights B F.w = q F.w * weights B F.w := by
      rw [← hs]; conv_rhs => rw [h1]
      rw [weight_single]
    rw [h1, Nat.eq_of_mul_eq_mul_right (weights_positive B _) h2]

namespace Tie
variable (T : Tie B F a b c)
include T

/-- The source of a wrap faces the critical power of the pivot, except when the wrap is
a pure power of `y`. -/
theorem wrap_sing {p : Triple} (hp : p ∈ Wrap B F a) (hz : 0 < p.2.2) :
    ∃ r m n σ, p = (0, b + m, c + n) ∧ 0 < r ∧ r < a ∧ (0 < m ∨ 0 < n) ∧
      (r, m, n) ∈ MinGen (J B F) ∧ Sing B F.w σ ∧
      weight B (F.tri (r, m, n)) = σ * weights B F.w := by
  obtain ⟨r, m, n, rfl, h0, hr, hmn, hg, -, h⟩ := T.wrap_source hp
  obtain ⟨q, hq, hqw⟩ := (J_iff_tri _).1 hg.1
  obtain ⟨h1, h2⟩ := sing_of_pure (F := F) hq hqw (by simp) (fun s hs hsw => by
    obtain ⟨h1, h2, h3⟩ := h s hs hsw
    exact eq_single_w h1 h2 (h3 hz))
  exact ⟨r, m, n, _, rfl, h0, hr, hmn, hg, h1, h2⟩

variable (hpos : ∀ i, 0 < internalLoad B i)
include hpos

/-- With no critical pair there is at most one wrap. -/
theorem wrap_subsingleton (hc : 0 < c) : (Wrap B F a).Subsingleton := by
  intro p hp p' hp'
  have hz : ∀ p ∈ Wrap B F a, 0 < p.2.2 := by
    intro p hp
    obtain ⟨m, n, rfl, -⟩ := T.wrap_form hp
    simp only; omega
  obtain ⟨r, m, n, σ, rfl, h0, hr, hmn, hg, hs, hw⟩ := T.wrap_sing hp (hz p hp)
  obtain ⟨r', m', n', σ', rfl, h0', hr', hmn', hg', hs', hw'⟩ := T.wrap_sing hp' (hz _ hp')
  obtain rfl := hs.unique hs'
  have key : ∀ g : Triple, 0 < g.1 → weight B (F.tri g) = σ * weights B F.w →
      ¬ Conn B (Finsupp.single F.w σ) (F.tri g) := by
    intro g hg _ hc
    have := DFunLike.congr_fun (hs.conn_eq hc) F.x
    simp [F.wx] at this; omega
  have hcg : Conn B (F.tri (r, m, n)) (F.tri (r', m', n')) :=
    (two_components hpos (by rw [weight_single, hw]) (by rw [weight_single, hw'])
      (key _ h0 hw)).resolve_left (key _ h0' hw')
  have : ((r, m, n) : Triple) = (r', m', n') :=
    rel_eq hr hr' (T.nf.rel_of_conn hcg (fun s hs' => by
      by_contra h
      have h1 := hs.2.2 s (hs'.weight_eq.symm.trans hw)
      rcases h1 with h1 | h1
      · omega
      · rw [h1] at hs'; exact key _ h0 hw hs'.symm))
  simp only [Prod.mk.injEq] at this
  obtain ⟨-, rfl, rfl⟩ := this
  rfl

/-- The opposite component contains `x` when there is no critical pair. -/
theorem opposite (hsx : Sing B F.x a) (hc : 0 < c) (hno : ∀ i j, ¬ Pair B i j)
    {r m σ : ℕ} (hr : 0 < r) (hm : 0 < m) (hs : Sing B F.w σ)
    (hw : weight B (F.tri (r, m, 0)) = σ * weights B F.w)
    {β ζ : ℕ} (hζ : 0 < ζ) {q : Mono} (hq : weight B q = weight B (F.tri (0, β, ζ)))
    (hqw : 0 < q F.w) (hkw : ∀ s, Conn B (F.tri (0, β, ζ)) s → s F.w = 0) :
    ∃ s, Conn B q s ∧ 0 < s F.x := by
  by_contra hcon
  push Not at hcon
  have hnc : ¬ Conn B (F.tri (0, β, ζ)) q := fun h => by have := hkw q h; omega
  have hnz : ∀ s, Conn B q s → s F.z = 0 := by
    intro s hs
    by_contra h0
    exact hnc ((Conn.of_shared (hq.symm.trans hs.weight_eq) F.z (by simpa) (by omega)).trans
      hs.symm)
  have hgw : ¬ Conn B (F.tri (r, m, 0)) (Finsupp.single F.w σ) := by
    intro hc
    have := DFunLike.congr_fun (hs.conn_eq hc.symm) F.x
    simp [F.wx] at this; omega
  have hgw' : weight B (F.tri (r, m, 0)) = weight B (Finsupp.single F.w σ) := by
    rw [hw, weight_single]
  by_cases hβ : 0 < β
  · -- the opposite component would be the critical power of the pivot
    obtain ⟨hs', hw'⟩ := sing_of_pure (F := F) hq hqw (by simp) (fun s hs hsw => by
      have hcq : Conn B q s := Conn.of_shared (hq.trans hs.symm) F.w hqw hsw
      refine eq_single_w (by have := hcon s hcq; omega) ?_ (hnz s hcq)
      by_contra h0
      have := hkw s (Conn.of_shared hs.symm F.y (by simpa) (by omega)); omega)
    rw [hs'.unique hs, ← hw] at hw'
    exact small hpos hq.symm hnc (.refl B _) (.refl B _)
      (Conn.of_shared hw' F.y (by simpa) (by simpa)) F.yz F.xy.symm F.xz.symm
      (by simpa) (by simpa) (by simpa)
  obtain rfl : β = 0 := by omega
  -- `z^ζ` is critical
  obtain ⟨ζ₀, hz⟩ := exists_sing B F.z
  have hkeq : F.tri (0, 0, ζ) = Finsupp.single F.z ζ := by
    apply F.ext <;> simp [F.wz.symm, F.xz.symm, F.yz.symm]
  have hkwt : weight B (F.tri (0, 0, ζ)) = ζ * weights B F.z := by rw [hkeq, weight_single]
  obtain ⟨v, i, j, hv, hij, hi, hj⟩ := hz.faces.resolve_right (fun ⟨j, h⟩ => hno _ _ h)
  have hvz : v F.z = 0 := by
    rcases hz.2.2 v hv with h | h
    · exact h
    · exfalso; apply hij
      rw [h] at hi hj
      have h1 : F.z = i := by by_contra h1; simp [h1] at hi
      have h2 : F.z = j := by by_contra h2; simp [h2] at hj
      exact h1.symm.trans h2
  have hzi : F.z ≠ i := by rintro rfl; omega
  have hzj : F.z ≠ j := by rintro rfl; omega
  have hζeq : ζ = ζ₀ := by
    rcases lt_trichotomy ζ ζ₀ with h | h | h
    · exfalso
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h
      have hqz := hnz q (.refl B _)
      rcases hz.2.2 (q + Finsupp.single F.z (l + 1))
        (by rw [map_add, weight_single, hq, hkwt]; ring) with h1 | h1
      · simp at h1
      · have := DFunLike.congr_fun h1 F.z
        simp [hqz] at this; omega
    · exact h
    · exfalso
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h
      have hcv : Conn B (F.tri (0, 0, ζ₀ + l + 1)) (v + Finsupp.single F.z (l + 1)) :=
        Conn.of_shared (by rw [map_add, weight_single, hv, hkwt]; ring) F.z (by simp) (by simp)
      exact small hpos hq.symm hnc (.refl B _) hcv hcv hzi hzj hij (by simp)
        (by simp; omega) (by simp; omega)
  subst hζeq
  have hdisj : ∀ s, weight B s = ζ * weights B F.z → s = Finsupp.single F.z ζ ∨ Conn B q s := by
    intro s hs'
    rcases two_components hpos (s := s) hq.symm (hkwt.trans hs'.symm) hnc with h | h
    · rw [hkeq] at h; exact Or.inl (hz.conn_eq h)
    · exact Or.inr h
  have hvq : Conn B q v := (hdisj v hv).resolve_left (by rintro rfl; simp at hvz; omega)
  have hvx := hcon v hvq
  have hvwy : 0 < v F.w ∧ 0 < v F.y := by
    rcases F.all i with rfl | rfl | rfl | rfl <;> rcases F.all j with rfl | rfl | rfl | rfl <;>
      first | exact ⟨hi, hj⟩ | exact ⟨hj, hi⟩ | exact absurd rfl hij | omega
  -- the critical degree of `y` omits one of the other variables
  obtain ⟨η, hy⟩ := exists_sing B F.y
  have homit : Avoid B F.w (η * weights B F.y) ∨ Avoid B F.x (η * weights B F.y) ∨
      Avoid B F.z (η * weights B F.y) := by
    by_contra hall
    push Not at hall
    obtain ⟨h1, h2, h3⟩ := hall
    obtain ⟨s1, e1, p1⟩ := (avoid_or_uses B _ _).resolve_left h1
    obtain ⟨s2, e2, p2⟩ := (avoid_or_uses B _ _).resolve_left h2
    obtain ⟨s3, e3, p3⟩ := (avoid_or_uses B _ _).resolve_left h3
    obtain ⟨q0, e0, z0⟩ := hy.2.1
    have hn0 : ¬ Conn B (Finsupp.single F.y η) q0 := by
      intro h; rw [hy.conn_eq h] at z0; simp at z0; have := hy.1; omega
    have hw0 : weight B (Finsupp.single F.y η) = weight B q0 := by rw [weight_single, e0]
    have link : ∀ s k, k ≠ F.y → weight B s = η * weights B F.y → 0 < s k → Conn B q0 s := by
      intro s k hk hs' hsk
      refine (two_components hpos hw0 (by rw [weight_single, hs']) hn0).resolve_left ?_
      intro h; rw [hy.conn_eq h] at hsk; simp [hk.symm] at hsk
    exact small hpos hw0.symm (fun h => hn0 h.symm) (link s1 _ F.wy e1 p1) (link s2 _ F.xy e2 p2)
      (link s3 _ F.yz.symm e3 p3) F.wx F.wz F.xz p1 p2 p3
  rcases homit with h | h | h
  · have hd := omit_unique hpos hy.betti hsx.betti h (by
      intro u hu
      by_contra h0
      exact T.avoid ⟨u, by simpa using hu, by omega⟩)
    rcases hy.2.2 (F.mk' 0 0 b c) (by rw [F.weight_mk, hd, T.heq]; ring) with h1 | h1
    · simp at h1; have := T.hb; omega
    · have := DFunLike.congr_fun h1 F.z
      simp [F.yz] at this; omega
  · have hd := omit_unique hpos hy.betti hz.betti h (by
      intro u hu
      rcases hdisj u hu with rfl | h
      · simp [F.xz.symm]
      · have := hcon u h; omega)
    rcases hy.2.2 v (by rw [hv, hd]) with h1 | h1
    · omega
    · have := DFunLike.congr_fun h1 F.w
      simp [F.wy.symm] at this; omega
  · have hd := omit_unique hpos hy.betti hs.betti h (by
      intro u hu
      by_contra h0
      have hcu := (two_components hpos (s := u) hgw' (hw.trans hu.symm) hgw).resolve_right (by
        intro h; rw [hs.conn_eq h] at h0; simp [F.wz] at h0)
      exact small hpos hgw' hgw (.refl B _) (.refl B _) hcu F.xy F.xz F.yz (by simpa) (by simpa)
        (by omega))
    rcases hy.2.2 (F.tri (r, m, 0)) (by rw [hw, hd]) with h1 | h1
    · simp at h1; omega
    · have := DFunLike.congr_fun h1 F.x
      simp [F.xy.symm] at this; omega

end Tie
end NSShort
