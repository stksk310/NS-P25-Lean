import NS25Lean.AppendixBRigidity
import NS25Lean.FourBasePreparation

/-!
# Connectivity of factorizations

`Conn B u v` says that `u` and `v` have the same weight and lie in the same
component of the factorization graph.  `Avoid B w d` says that no factorization
of `d` uses the variable `w`, i.e. `d` is an Apéry weight if `d` is attained.
-/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup}

abbrev Mono := Fin 4 →₀ ℕ

def Conn (B : Data Gamma) (u v : Mono) : Prop :=
  ∃ (d : ℕ) (hu : weight B u = d) (hv : weight B v = d),
    (fiberGraph B d).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem Conn.weight_eq {B : Data Gamma} {u v : Mono} (h : Conn B u v) :
    weight B u = weight B v := by
  obtain ⟨d, hu, hv, -⟩ := h; exact hu.trans hv.symm

theorem Conn.refl (B : Data Gamma) (u : Mono) : Conn B u u := ⟨_, rfl, rfl, .refl _⟩

theorem Conn.symm {B : Data Gamma} {u v : Mono} (h : Conn B u v) : Conn B v u := by
  obtain ⟨d, hu, hv, h⟩ := h; exact ⟨d, hv, hu, h.symm⟩

theorem Conn.trans {B : Data Gamma} {u v s : Mono} (h : Conn B u v) (h' : Conn B v s) :
    Conn B u s := by
  obtain ⟨d, hu, hv, h⟩ := h
  obtain ⟨e, hv', hs, h'⟩ := h'
  obtain rfl : d = e := hv.symm.trans hv'
  exact ⟨d, hu, hs, h.trans h'⟩

theorem Conn.of_shared {B : Data Gamma} {u v : Mono} (h : weight B u = weight B v)
    (i : Fin 4) (hu : 0 < u i) (hv : 0 < v i) : Conn B u v :=
  ⟨_, h, rfl, SimpleGraph.ConnectedComponent.exact
    (same_component_of_shared B _ ⟨u, h⟩ ⟨v, rfl⟩ i hu hv)⟩

theorem conn_iff_component {B : Data Gamma} {d : ℕ} (u v : FactorizationFiber B d) :
    Conn B u.val v.val ↔
      (fiberGraph B d).connectedComponentMk u = (fiberGraph B d).connectedComponentMk v := by
  constructor
  · rintro ⟨e, hu, hv, h⟩
    obtain rfl : d = e := u.property.symm.trans hu
    exact SimpleGraph.ConnectedComponent.sound h
  · intro h
    exact ⟨d, u.property, v.property, SimpleGraph.ConnectedComponent.exact h⟩

/-- Induction along a path of factorizations sharing variables. -/
theorem Conn.induct {B : Data Gamma} {u v : Mono} (h : Conn B u v) (P : Mono → Prop)
    (h0 : P u)
    (step : ∀ s t, Conn B u s → P s → weight B s = weight B t → s ≠ t →
      (∃ i, 0 < s i ∧ 0 < t i) → P t) : P v := by
  obtain ⟨d, hu, hv, ⟨p⟩⟩ := h
  suffices H : ∀ (s t : FactorizationFiber B d) (_ : (fiberGraph B d).Walk s t),
      Conn B u s.val → P s.val → P t.val from H _ _ p (Conn.refl B u) h0
  intro s t q
  induction q with
  | nil => exact fun _ h => h
  | @cons s m t hadj q ih =>
    intro hc hs
    obtain ⟨hne, i, h1, h2⟩ := hadj
    have hw : weight B s.val = weight B m.val := s.property.trans m.property.symm
    exact ih (hc.trans (Conn.of_shared hw i h1 h2))
      (step _ _ hc hs hw (fun h => hne (Subtype.ext h)) ⟨i, h1, h2⟩)

theorem betti_of_not_conn {B : Data Gamma} {u v : Mono} (h : weight B u = weight B v)
    (hn : ¬ Conn B u v) : Betti B (weight B u) := by
  rw [betti_iff_nontrivial]
  exact ⟨_, _, fun he => hn ((conn_iff_component ⟨u, rfl⟩ ⟨v, h.symm⟩).2 he)⟩

def Avoid (B : Data Gamma) (w : Fin 4) (d : ℕ) : Prop := ∀ u, weight B u = d → u w = 0

theorem weight_sub_single (B : Data Gamma) (u : Mono) (i : Fin 4) (hi : 0 < u i) :
    weight B (u - Finsupp.single i 1) + weights B i = weight B u := by
  simpa using remove_copies B u i 1 hi

theorem avoid_or_uses (B : Data Gamma) (w : Fin 4) (d : ℕ) :
    Avoid B w d ∨ ∃ u, weight B u = d ∧ 0 < u w := by
  by_cases h : Avoid B w d
  · exact Or.inl h
  · right
    simp only [Avoid, not_forall] at h
    obtain ⟨u, hu, hne⟩ := h
    exact ⟨u, hu, Nat.pos_of_ne_zero hne⟩

/-- Two monomials differ by an integer multiple of `δ`. -/
def Rel (δ : Fin 4 → ℤ) (u v : Mono) : Prop := ∃ j : ℤ, ∀ i, (u i : ℤ) - v i = j * δ i

theorem Rel.refl (δ : Fin 4 → ℤ) (u : Mono) : Rel δ u u := ⟨0, by simp⟩
theorem Rel.symm {δ : Fin 4 → ℤ} {u v : Mono} (h : Rel δ u v) : Rel δ v u := by
  obtain ⟨j, h⟩ := h; exact ⟨-j, fun i => by have := h i; linarith⟩
theorem Rel.trans {δ : Fin 4 → ℤ} {u v s : Mono} (h : Rel δ u v) (h' : Rel δ v s) :
    Rel δ u s := by
  obtain ⟨j, h⟩ := h; obtain ⟨k, h'⟩ := h'
  exact ⟨j + k, fun i => by have := h i; have := h' i; linarith⟩

/-- Every Apéry weight has its factorizations on one line of direction `δ`. -/
def NF (B : Data Gamma) (w : Fin 4) (δ : Fin 4 → ℤ) : Prop :=
  ∀ u v, weight B u = weight B v → Avoid B w (weight B u) → Rel δ u v

theorem rel_of_edge {δ : Fin 4 → ℤ} {s t : Mono} {i : Fin 4}
    (hs : 0 < s i) (ht : 0 < t i)
    (h : Rel δ (s - Finsupp.single i 1) (t - Finsupp.single i 1)) : Rel δ s t := by
  obtain ⟨j, h⟩ := h
  refine ⟨j, fun k => ?_⟩
  have := h k
  rw [← this]
  by_cases hk : k = i
  · subst hk; simp; omega
  · simp [Ne.symm hk]

/-- Normal forms exist as soon as the components of the Betti degrees omitting `w`
are linked by `δ`. -/
theorem nf_of_links (B : Data Gamma) (w : Fin 4) (δ : Fin 4 → ℤ)
    (H : ∀ u v, weight B u = weight B v → ¬ Conn B u v → Avoid B w (weight B u) →
      ∃ u' v', Conn B u u' ∧ Conn B v v' ∧ Rel δ u' v') : NF B w δ := by
  suffices h : ∀ d u v, weight B u = d → weight B v = d → Avoid B w d → Rel δ u v from
    fun u v huv ha => h _ u v rfl huv.symm ha
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hcomp : ∀ u v, weight B u = d → Avoid B w d → Conn B u v → Rel δ u v := by
      intro u v hu ha hc
      refine hc.induct (fun s => Rel δ u s) (Rel.refl _ _) ?_
      rintro s t hus hs hst - ⟨i, h1, h2⟩
      have ws := weight_sub_single B s i h1
      have wt := weight_sub_single B t i h2
      have hp := weights_positive B i
      have hsd : weight B s = d := hus.weight_eq.symm.trans hu
      refine hs.trans (rel_of_edge h1 h2 (ih (weight B (s - Finsupp.single i 1))
        (by omega) _ _ rfl (by omega) ?_))
      intro q hq
      have := ha (q + Finsupp.single i 1) (by rw [map_add, weight_single]; omega)
      simp only [Finsupp.add_apply] at this; omega
    intro u v hu hv ha
    by_cases hc : Conn B u v
    · exact hcomp u v hu ha hc
    · obtain ⟨u', v', h1, h2, h3⟩ := H u v (hu.trans hv.symm) hc (hu ▸ ha)
      exact (hcomp u u' hu ha h1).trans (h3.trans (hcomp v v' hv ha h2).symm)

/-- In a component avoiding `w` all members lie on one line. -/
theorem NF.rel_of_conn {B : Data Gamma} {w : Fin 4} {δ : Fin 4 → ℤ} (hN : NF B w δ)
    {u v : Mono} (h : Conn B u v) (ha : ∀ q, Conn B u q → q w = 0) : Rel δ u v := by
  refine h.induct (fun s => Rel δ u s) (Rel.refl _ _) ?_
  rintro s t hus hs hst - ⟨i, h1, h2⟩
  have ws := weight_sub_single B s i h1
  have wt := weight_sub_single B t i h2
  refine hs.trans (rel_of_edge h1 h2 (hN _ _ (by omega) ?_))
  intro q hq
  have hc : Conn B s (q + Finsupp.single i 1) :=
    Conn.of_shared (by rw [map_add, weight_single]; omega) i h1 (by simp)
  have := ha _ (hus.trans hc)
  simp only [Finsupp.add_apply] at this; omega

/-- If a component contains `w`, some member on the line of `u` can lose a variable
and still have a factorization using `w`. -/
theorem NF.exit {B : Data Gamma} {w : Fin 4} {δ : Fin 4 → ℤ} (hN : NF B w δ)
    {u q : Mono} (h : Conn B u q) (hu : u w = 0) (hq : 0 < q w) :
    ∃ p i, Rel δ u p ∧ weight B u = weight B p ∧ 0 < p i ∧ i ≠ w ∧
      ∃ s, weight B s + weights B i = weight B p ∧ 0 < s w := by
  by_contra hno
  push Not at hno
  have : Rel δ u q ∧ q w = 0 := by
    refine h.induct (fun s => Rel δ u s ∧ s w = 0) ⟨Rel.refl _ _, hu⟩ ?_
    rintro s t hus ⟨hs, hs0⟩ hst - ⟨i, h1, h2⟩
    have ws := weight_sub_single B s i h1
    have wt := weight_sub_single B t i h2
    have hiw : i ≠ w := by rintro rfl; omega
    have hav : Avoid B w (weight B (s - Finsupp.single i 1)) := by
      intro r hr
      have := hno s i hs hus.weight_eq h1 hiw r (by omega)
      omega
    refine ⟨hs.trans (rel_of_edge h1 h2 (hN _ _ (by omega) hav)), ?_⟩
    have := hav (t - Finsupp.single i 1) (by omega)
    simpa [Finsupp.single_apply, hiw] using this
  omega

/-- Counting representatives of components avoiding `w`. -/
theorem count_le (B : Data Gamma) (w : Fin 4) (S : Set Mono)
    (hS : ∀ u ∈ S, ∃ q, weight B q = weight B u ∧ 0 < q w)
    (hw : ∀ u ∈ S, ∀ q, Conn B u q → q w = 0)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, Conn B u v → u = v) :
    S.Finite ∧ S.ncard + internalLoad B w ≤ Presentation.rho Gamma := by
  classical
  have hbetti : ∀ u ∈ S, weight B u ∈ bettiDegrees B := by
    intro u hu
    obtain ⟨q, hq, hqw⟩ := hS u hu
    rw [mem_bettiDegrees]
    exact betti_of_not_conn hq.symm (fun hc => by have := hw u hu q hc; omega)
  have hfin : S.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (bettiDegrees B).finite_toSet
      (t := fun d => Set.range (fun u : FactorizationFiber B d => u.val))
      (fun d _ => Set.finite_range _)) ?_
    intro u hu
    simp only [Set.mem_iUnion]
    exact ⟨_, hbetti u hu, ⟨u, rfl⟩, rfl⟩
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin, rho_eq_betti_sum B, internalLoad_eq_sum,
    Finset.card_eq_sum_card_fiberwise (f := fun u => weight B u) (t := bettiDegrees B)
      (fun u hu => hbetti u (by simpa using hu)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  let _ := Fintype.ofFinite (FiberComponent B d)
  have hcc : componentCount B d = Fintype.card (FiberComponent B d) := by
    simp [componentCount, Nat.card_eq_fintype_card]
  by_cases hv : w ∈ fiberVariables B d
  · rw [ite_eq_right (not_not.2 hv), add_zero]
    obtain ⟨q, hq⟩ := (mem_variables B d w).1 hv
    let f : Mono → FiberComponent B d := fun u =>
      if h : weight B u = d then (fiberGraph B d).connectedComponentMk ⟨u, h⟩
      else (fiberGraph B d).connectedComponentMk q
    have hle : (hfin.toFinset.filter fun u => weight B u = d).card ≤
        (Finset.univ.erase ((fiberGraph B d).connectedComponentMk q)).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro u hu
        have hu := Finset.mem_filter.1 hu
        refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun he => ?_, Finset.mem_univ _⟩)
        simp only [f, dite_eq_left hu.2] at he
        have := hw _ (by simpa using hu.1) q.val ((conn_iff_component ⟨u, hu.2⟩ q).2 he)
        omega
      · intro u hu v hv huv
        have hu := Finset.mem_filter.1 hu
        have hv := Finset.mem_filter.1 hv
        simp only [f, dite_eq_left hu.2, dite_eq_left hv.2] at huv
        exact hinj _ (by simpa using hu.1) _ (by simpa using hv.1)
          ((conn_iff_component ⟨u, hu.2⟩ ⟨v, hv.2⟩).2 huv)
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← hcc] at hle
  · rw [ite_eq_left hv]
    have : (hfin.toFinset.filter fun u => weight B u = d) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun u hu he => ?_
      obtain ⟨q, hq, hqw⟩ := hS u (by simpa using hu)
      exact hv ((mem_variables B d w).2 ⟨⟨q, hq.trans he⟩, hqw⟩)
    rw [this]; simp

end NSShort
