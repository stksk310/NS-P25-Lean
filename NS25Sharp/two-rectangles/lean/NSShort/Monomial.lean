import NSShort.Pivot

/-! # The monomial case: no Betti degree omits the pivot -/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame}

/-- The monomial of an exponent triple. -/
def Frame.tri (F : Frame) (p : Triple) : Mono := F.mk' 0 p.1 p.2.1 p.2.2

@[simp] theorem tri_w (p : Triple) : F.tri p F.w = 0 := by simp [Frame.tri]
@[simp] theorem tri_x (p : Triple) : F.tri p F.x = p.1 := by simp [Frame.tri]
@[simp] theorem tri_y (p : Triple) : F.tri p F.y = p.2.1 := by simp [Frame.tri]
@[simp] theorem tri_z (p : Triple) : F.tri p F.z = p.2.2 := by simp [Frame.tri]

theorem weight_tri (p : Triple) : weight B (F.tri p) =
    p.1 * weights B F.x + p.2.1 * weights B F.y + p.2.2 * weights B F.z := by
  simp [Frame.tri, F.weight_mk]

theorem tri_injective : Function.Injective F.tri := by
  intro p q h
  have h1 := DFunLike.congr_fun h F.x
  have h2 := DFunLike.congr_fun h F.y
  have h3 := DFunLike.congr_fun h F.z
  simp only [tri_x, tri_y, tri_z] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem eq_tri {u : Mono} (h : u F.w = 0) : u = F.tri (u F.x, u F.y, u F.z) := by
  apply F.ext <;> simp [h]

theorem J_iff_tri (p : Triple) :
    J B F p.1 p.2.1 p.2.2 ↔ ∃ u, weight B u = weight B (F.tri p) ∧ 0 < u F.w := by
  rw [weight_tri]; rfl

/-- Removing a variable from a minimal element of `J` gives an Apéry weight. -/
theorem minGen_avoid {p : Triple} (hp : p ∈ MinGen (J B F)) (i : Fin 4)
    (hi : 0 < F.tri p i) : Avoid B F.w (weight B (F.tri p - Finsupp.single i 1)) := by
  intro q hq
  by_contra h0
  have hiw : i ≠ F.w := by rintro rfl; simp at hi
  obtain ⟨m, hm⟩ : ∃ m : Mono, m = F.tri p - Finsupp.single i 1 := ⟨_, rfl⟩
  have hle : ∀ k, m k ≤ F.tri p k := fun k => by rw [hm]; simp
  rw [← hm] at hq
  have e := eq_tri (F := F) (u := m) (by have := hle F.w; simpa using this)
  obtain ⟨p', hp'⟩ : ∃ p' : Triple, p' = (m F.x, m F.y, m F.z) := ⟨_, rfl⟩
  rw [← hp'] at e
  have hJ : J B F p'.1 p'.2.1 p'.2.2 := (J_iff_tri p').2 ⟨q, by rw [hq, e], by omega⟩
  have := hp.2 _ _ _ (by simpa [hp'] using hle F.x) (by simpa [hp'] using hle F.y)
    (by simpa [hp'] using hle F.z) hJ

  have this : p' = p := this
  rw [this, hm] at e
  have := DFunLike.congr_fun e i
  simp at this; omega

/-- Triples counted through components that avoid the pivot. -/
theorem triple_count (S : Set Triple) (hS : ∀ p ∈ S, J B F p.1 p.2.1 p.2.2)
    (hw : ∀ p ∈ S, ∀ q, Conn B (F.tri p) q → q F.w = 0)
    (hinj : ∀ p ∈ S, ∀ p' ∈ S, Conn B (F.tri p) (F.tri p') → p = p') :
    S.Finite ∧ S.ncard + internalLoad B F.w ≤ Presentation.rho Gamma := by
  obtain ⟨h1, h2⟩ := count_le B F.w (F.tri '' S)
    (by rintro _ ⟨p, hp, rfl⟩; exact (J_iff_tri p).1 (hS p hp))
    (by rintro _ ⟨p, hp, rfl⟩; exact hw p hp)
    (by rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h; rw [hinj p hp p' hp' h])
  rw [Set.ncard_image_of_injective _ tri_injective] at h2
  exact ⟨h1.of_finite_image tri_injective.injOn, h2⟩

theorem mono_nf (h0 : internalLoad B F.w = 0) : NF B F.w 0 := by
  refine nf_of_links B F.w 0 fun u v huv hn ha => ?_
  refine absurd (betti_of_not_conn huv hn) (not_betti_of_internalLoad_zero B _ h0 _ ?_)
  rw [mem_variables]
  rintro ⟨q, hq⟩
  have := ha q.val q.property
  omega

theorem rel_zero {u v : Mono} (h : Rel 0 u v) : u = v := by
  obtain ⟨j, h⟩ := h
  ext i; have := h i; simp at this; omega

/-- With a monomial pivot a minimal element is alone in its component. -/
theorem mono_isolated (h0 : internalLoad B F.w = 0) {p : Triple} (hp : p ∈ MinGen (J B F))
    {q : Mono} (h : Conn B (F.tri p) q) : q = F.tri p := by
  refine h.induct (fun s => s = F.tri p) rfl ?_
  rintro s t - rfl hst - ⟨i, h1, h2⟩
  have ws := weight_sub_single B _ i h1
  have wt := weight_sub_single B t i h2
  exact (rel_zero (rel_of_edge h1 h2 (mono_nf h0 _ _ (by omega) (minGen_avoid hp i h1)))).symm

/-- A generator using all three variables faces a pure power of the pivot. -/
theorem mono_full_opposite (h0 : internalLoad B F.w = 0) {p : Triple}
    (hp : p ∈ FullGen (J B F)) {q : Mono} (hq : weight B q = weight B (F.tri p))
    (hne : q ≠ F.tri p) : q = Finsupp.single F.w (q F.w) := by
  obtain ⟨hp, hx, hy, hz⟩ := hp
  have key : ∀ i, 0 < F.tri p i → q i = 0 := by
    intro i hi
    by_contra hn
    exact hne (mono_isolated h0 hp (Conn.of_shared hq.symm i hi (by omega)))
  have a := key F.x (by simpa)
  have b := key F.y (by simpa)
  have c := key F.z (by simpa)
  apply F.ext <;> simp [a, b, c, F.wx, F.wy, F.wz]

theorem mono_full_exists_pure (h0 : internalLoad B F.w = 0) {p : Triple}
    (hp : p ∈ FullGen (J B F)) : ∃ n, 0 < n ∧ weight B (F.tri p) = n * weights B F.w := by
  obtain ⟨q, hq, hqw⟩ := (J_iff_tri p).1 hp.1.1
  have := mono_full_opposite h0 hp hq (by rintro rfl; simp at hqw)
  refine ⟨q F.w, hqw, ?_⟩
  rw [← hq, this, weight_single]; simp

theorem mono_full_le_one (h0 : internalLoad B F.w = 0) : (FullGen (J B F)).ncard ≤ 1 := by
  have aux : ∀ p ∈ FullGen (J B F), ∀ p' ∈ FullGen (J B F),
      weight B (F.tri p) ≤ weight B (F.tri p') → p = p' := by
    intro p hp p' hp' hle
    obtain ⟨n, hn, h⟩ := mono_full_exists_pure h0 hp
    obtain ⟨n', hn', h'⟩ := mono_full_exists_pure h0 hp'
    have hnn : n ≤ n' := by
      rw [h, h'] at hle; exact Nat.le_of_mul_le_mul_right hle (weights_positive B _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnn
    have := mono_isolated h0 hp'.1 (q := F.tri p + Finsupp.single F.w k)
      (Conn.of_shared (by rw [map_add, weight_single, h, h', add_mul]) F.x
        (by simpa using hp'.2.1) (by have := hp.2.1; simp; omega))
    have hk := DFunLike.congr_fun this F.w
    simp at hk
    subst hk
    exact tri_injective (by simpa using this)
  have hs : (FullGen (J B F)).Subsingleton := by
    intro p hp p' hp'
    rcases le_total (weight B (F.tri p)) (weight B (F.tri p')) with h | h
    · exact aux p hp p' hp' h
    · exact (aux p' hp' p hp h).symm
  exact (Set.ncard_le_one hs.finite).2 fun a ha b hb => hs ha hb

end NSShort
