import NSShort.Monomial

/-!
# A single binomial

At a pivot omitted by exactly one Betti degree, that degree supplies
`x^a ~ y^b z^c`.  Cutting further by `x ≥ a` gives the initial ideal.
-/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame} {a b c : ℕ}

/-- The direction `x^a / (y^b z^c)`. -/
def tieDir (F : Frame) (a b c : ℕ) : Fin 4 → ℤ :=
  fun i => (F.mk' 0 a 0 0 i : ℤ) - F.mk' 0 0 b c i

structure Tie (B : Data Gamma) (F : Frame) (a b c : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  heq : a * weights B F.x = b * weights B F.y + c * weights B F.z
  avoid : ¬ J B F a 0 0
  nf : NF B F.w (tieDir F a b c)
  load : internalLoad B F.w = 1

/-- The initial ideal. -/
def Ini (B : Data Gamma) (F : Frame) (a : ℕ) (p q r : ℕ) : Prop := J B F p q r ∨ a ≤ p

theorem ini_up : UpClosed (Ini B F a) := by
  intro p q r p' q' r' hp hq hr h
  rcases h with h | h
  · exact Or.inl (J_up _ _ _ _ _ _ hp hq hr h)
  · exact Or.inr (h.trans hp)

/-- Minimal elements whose component returns to the pivot. -/
def Wrap (B : Data Gamma) (F : Frame) (a : ℕ) : Set Triple :=
  {p | p ∈ MinGen (J B F) ∧ p.1 < a ∧ ∃ q, Conn B (F.tri p) q ∧ 0 < q F.w}

namespace Tie
variable (T : Tie B F a b c)

theorem rel_coords {u v : Mono} (h : Rel (tieDir F a b c) u v) : ∃ j : ℤ,
    (u F.x : ℤ) - v F.x = j * a ∧ (u F.y : ℤ) - v F.y = - (j * b) ∧
      (u F.z : ℤ) - v F.z = - (j * c) := by
  obtain ⟨j, h⟩ := h
  have h1 := h F.x; have h2 := h F.y; have h3 := h F.z
  simp only [tieDir, Frame.mk_x, Frame.mk_y, Frame.mk_z] at h1 h2 h3
  push_cast at h1 h2 h3
  exact ⟨j, by linarith, by linarith, by linarith⟩

theorem mem_minGen {p : Triple} (hp : p ∈ MinGen (Ini B F a)) :
    p = (a, 0, 0) ∨ (p ∈ MinGen (J B F) ∧ p.1 < a) := by
  by_cases h : a ≤ p.1
  · exact Or.inl (hp.2 a 0 0 h (Nat.zero_le _) (Nat.zero_le _) (Or.inr le_rfl)).symm
  · refine Or.inr ⟨⟨hp.1.resolve_right h, fun i j k h1 h2 h3 hJ => hp.2 i j k h1 h2 h3
      (Or.inl hJ)⟩, by omega⟩

theorem rel_eq {p p' : Triple} (hp : p.1 < a) (hp' : p'.1 < a)
    (h : Rel (tieDir F a b c) (F.tri p) (F.tri p')) : p = p' := by
  obtain ⟨j, h1, h2, h3⟩ := rel_coords h
  simp only [tri_x, tri_y, tri_z] at h1 h2 h3
  have hj : j = 0 := by
    by_contra hj
    rcases lt_or_gt_of_ne hj with h | h <;> nlinarith
  subst hj
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

include T
/-- The form of a wrap. -/
theorem wrap_form {p : Triple} (hp : p ∈ Wrap B F a) :
    ∃ m n, p = (0, b + m, c + n) ∧ J B F (a - 1) m n := by
  obtain ⟨hm, hpa, q, hq, hqw⟩ := hp
  obtain ⟨P, i, hrel, hw, hPi, hiw, s, hs, hsw⟩ := T.nf.exit hq (by simp) hqw
  have hpi : F.tri p i = 0 := by
    by_contra h0
    have h1 := weight_sub_single B (F.tri p) i (by omega)
    have := minGen_avoid hm i (by omega) s (by omega)
    omega
  obtain ⟨j, h1, h2, h3⟩ := rel_coords hrel
  simp only [tri_x, tri_y, tri_z] at h1 h2 h3
  have ha := T.ha; have hb := T.hb
  rcases F.all i with rfl | rfl | rfl | rfl
  · exact absurd rfl hiw
  · simp only [tri_x] at hpi
    have hj : j ≤ -1 := by
      by_contra hj; have : 0 ≤ j := by omega
      nlinarith
    obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le (show b ≤ p.2.1 by nlinarith)
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_of_le (show c ≤ p.2.2 by nlinarith)
    refine ⟨m, n, Prod.ext hpi (Prod.ext hm' hn'), s, ?_, hsw⟩
    have e := T.heq
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
    rw [weight_tri, hpi, hm', hn'] at hw
    simp only [Nat.add_sub_cancel]
    linarith
  · simp only [tri_y] at hpi
    have hj : 1 ≤ j := by
      by_contra hj; have : j ≤ 0 := by omega
      nlinarith
    nlinarith
  · simp only [tri_z] at hpi
    have hj : 1 ≤ j := by
      by_contra hj; have : j ≤ 0 := by omega
      nlinarith
    nlinarith

/-- A wrap comes from a unique mixed generator `x^r y^m z^n`, and the factorizations of
that generator using the pivot are severely restricted. -/
theorem wrap_source {p : Triple} (hp : p ∈ Wrap B F a) :
    ∃ r m n, p = (0, b + m, c + n) ∧ 0 < r ∧ r < a ∧ (0 < m ∨ 0 < n) ∧
      (r, m, n) ∈ MinGen (J B F) ∧ (∀ q, Conn B (F.tri (r, m, n)) q → q F.w = 0) ∧
      ∀ q, weight B q = weight B (F.tri (r, m, n)) → 0 < q F.w →
        q F.x = 0 ∧ q F.y = 0 ∧ (0 < c + n → q F.z = 0) := by
  classical
  obtain ⟨m, n, rfl, hJ⟩ := T.wrap_form hp
  have ha := T.ha; have hb := T.hb; have e := T.heq
  have hmin := hp.1.2
  simp only at hmin
  have hex : ∃ r, J B F r m n := ⟨_, hJ⟩
  obtain ⟨r, hr, hrmin⟩ : ∃ r, J B F r m n ∧ ∀ r' < r, ¬ J B F r' m n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r' h => Nat.find_min hex h⟩
  have hra : r < a := by
    by_contra h; exact hrmin (a - 1) (by omega) hJ
  have hr0 : 0 < r := by
    by_contra h
    obtain rfl : r = 0 := by omega
    have := hmin 0 m n (by omega) (by omega) (by omega) hr
    simp at this; omega
  -- lowering `y` or `z` in `x^r y^m z^n` would lower the wrap
  have lift : ∀ m' n', m' ≤ m → n' ≤ n → J B F r m' n' → m' = m ∧ n' = n := by
    intro m' n' h1 h2 h
    have h' : J B F 0 (b + m') (c + n') :=
      J_congr (a := a) (b := m') (c := n') (by linarith)
        (J_up _ _ _ _ _ _ hra.le le_rfl le_rfl h)
    have := hmin 0 _ _ (by omega) (by omega) (by omega) h'
    simp at this; omega
  have hg : (r, m, n) ∈ MinGen (J B F) := by
    refine ⟨hr, fun i j k h1 h2 h3 h => ?_⟩
    simp only at h1 h2 h3
    obtain ⟨rfl, rfl⟩ := lift j k h2 h3 (J_up _ _ _ _ _ _ h1 le_rfl le_rfl h)
    have : i = r := by
      by_contra hne; exact hrmin i (by omega) h
    rw [this]
  have hav : ∀ q, Conn B (F.tri (r, m, n)) q → q F.w = 0 := by
    intro q hq
    by_contra h0
    obtain ⟨_, _, h, -⟩ := T.wrap_form (p := (r, m, n)) ⟨hg, hra, q, hq, by omega⟩
    simp at h; omega
  refine ⟨r, m, n, rfl, hr0, hra, ?_, hg, hav, ?_⟩
  · by_contra h
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    exact T.avoid (J_up _ _ _ _ _ _ hra.le le_rfl le_rfl hr)
  · intro q hq hqw
    have hcoord := F.weight_eq B q
    rw [hq, weight_tri] at hcoord
    simp only at hcoord
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hra.le
    refine ⟨?_, ?_, ?_⟩
    · by_contra h0
      have := hav q (Conn.of_shared hq.symm F.x (by simpa) (by omega))
      omega
    · by_contra h0
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
      have h' : J B F 0 (b' + m) (c + n) := by
        refine J_mk (q F.w) (q F.x + d) k (q F.z) hqw ?_
        rw [hk, Nat.succ_eq_add_one] at hcoord
        linarith
      have := hmin 0 _ _ (by omega) (by omega) (by omega) h'
      simp at this
    · intro hcn
      by_contra h0
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' hcn
      have h' : J B F 0 (b + m) l := by
        refine J_mk (q F.w) (q F.x + d) (q F.y) k hqw ?_
        rw [hk, Nat.succ_eq_add_one] at hcoord
        have : (c + n) * weights B F.z = (l + 1) * weights B F.z := by rw [hl]
        linarith
      have := hmin 0 _ _ (by omega) (by omega) (by omega) h'
      simp at this; omega

/-- The counts at a one-binomial pivot. -/
theorem counts (hW : (Wrap B F a).Finite) :
    (MinGen (Ini B F a)).Finite ∧ (Soc (Ini B F a)).Finite ∧
      (MinGen (Ini B F a)).ncard ≤ Presentation.rho Gamma + (Wrap B F a).ncard ∧
      (Soc (Ini B F a)).ncard + 2 ≤ (MinGen (Ini B F a)).ncard + (FullGen (Ini B F a)).ncard ∧
      Gamma.asRelativeIdeal.idealType ≤ (TrueSoc B F (Ini B F a)).ncard := by
  classical
  have ha := T.ha; have e := T.heq
  let S : Set Triple := {p | p ∈ MinGen (J B F) ∧ p.1 < a ∧ p ∉ Wrap B F a}
  have hSw : ∀ p ∈ S, ∀ q, Conn B (F.tri p) q → q F.w = 0 := by
    intro p hp q hq
    by_contra h0
    exact hp.2.2 ⟨hp.1, hp.2.1, q, hq, by omega⟩
  obtain ⟨hSf, hSc⟩ := triple_count (B := B) (F := F) S (fun p hp => hp.1.1) hSw
    (fun p hp p' hp' hc => rel_eq hp.2.1 hp'.2.1 (T.nf.rel_of_conn hc (hSw p hp)))
  rw [T.load] at hSc
  have hsub : MinGen (Ini B F a) ⊆ insert (a, 0, 0) (S ∪ Wrap B F a) := by
    intro p hp
    rcases mem_minGen hp with h | ⟨h1, h2⟩
    · exact Or.inl h
    · by_cases h : p ∈ Wrap B F a
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl ⟨h1, h2, h⟩)
  have hfin' := (hSf.union hW).insert (a, 0, 0)
  have hcard : (MinGen (Ini B F a)).ncard ≤ S.ncard + (Wrap B F a).ncard + 1 :=
    (Set.ncard_le_ncard hsub hfin').trans ((Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) 1))
  obtain ⟨hs, hle⟩ := staircase_bound (ini_up (B := B) (F := F) (a := a))
    (by rintro (h | h)
        · exact J_zero h
        · omega) ⟨_, Or.inl J_pure_y⟩ ⟨_, Or.inl J_pure_z⟩ (hfin'.subset hsub)
  have ht := NSShort.type_le B F (Ini B F a) (fun _ _ _ h => Or.inl h) (by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro q r h
      by_cases hp : a ≤ p
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
        have he : (a + k) * weights B F.x + q * weights B F.y + r * weights B F.z =
          k * weights B F.x + (b + q) * weights B F.y + (c + r) * weights B F.z := by linarith
        obtain ⟨p', q', r', h1, h2⟩ := ih k (by omega) (b + q) (c + r)
          (fun hJ => h (J_congr he.symm hJ))
        exact ⟨p', q', r', he.trans h1, h2⟩
      · exact ⟨p, q, r, rfl, fun h' => h'.elim h hp⟩) hs
  exact ⟨hfin'.subset hsub, hs, by omega, hle, ht⟩

end Tie
end NSShort
