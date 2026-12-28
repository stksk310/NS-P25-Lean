import NSShort.Binomial

/-!
# Shapes of Betti fibres when every variable is omitted somewhere

`Sing B i n`: `x_i^n` is alone in its component and has another factorization.
-/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma}

def Sing (B : Data Gamma) (i : Fin 4) (n : ℕ) : Prop :=
  0 < n ∧ (∃ q, weight B q = n * weights B i ∧ q i = 0) ∧
    ∀ q, weight B q = n * weights B i → q i = 0 ∨ q = Finsupp.single i n

theorem Sing.unique {i : Fin 4} {n m : ℕ} (h : Sing B i n) (h' : Sing B i m) : n = m := by
  have aux : ∀ {n m : ℕ}, Sing B i n → Sing B i m → n < m → False := by
    intro n m h h' hlt
    obtain ⟨q, hq, h0⟩ := h.2.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have := h'.2.2 (q + Finsupp.single i (k + 1))
      (by rw [map_add, weight_single, hq]; ring)
    rcases this with h1 | h1
    · simp at h1
    · have := DFunLike.congr_fun h1 i
      simp [h0] at this; have := h.1; omega
  rcases lt_trichotomy n m with h1 | h1 | h1
  · exact (aux h h' h1).elim
  · exact h1
  · exact (aux h' h h1).elim

theorem exists_sing (B : Data Gamma) (i : Fin 4) : ∃ n, Sing B i n := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ i := exists_ne i
  have hex : ∃ n, 0 < n ∧ ∃ q, weight B q = n * weights B i ∧ q i = 0 :=
    ⟨weights B j, weights_positive B j, Finsupp.single j (weights B i),
      by rw [weight_single, mul_comm], by simp [hj]⟩
  obtain ⟨n, ⟨h0, hq⟩, hmin⟩ : ∃ n, (0 < n ∧ ∃ q, weight B q = n * weights B i ∧ q i = 0) ∧
      ∀ m < n, ¬ (0 < m ∧ ∃ q, weight B q = m * weights B i ∧ q i = 0) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m h => Nat.find_min hex h⟩
  refine ⟨n, h0, hq, fun q hw => ?_⟩
  by_contra hno
  push Not at hno
  have hr := remove_copies B q i (q i) le_rfl
  have hp := weights_positive B i
  have hle : q i ≤ n := by
    by_contra hlt
    have : (n + 1) * weights B i ≤ q i * weights B i := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul] at this; omega
  rcases hle.lt_or_eq with hlt | he
  · refine hmin (n - q i) (by omega) ⟨by omega, q - Finsupp.single i (q i), ?_, by simp⟩
    rw [Nat.sub_mul]; omega
  · have hz : weight B (q - Finsupp.single i (q i)) = 0 := by rw [he] at hr ⊢; omega
    apply hno.2
    ext k
    by_cases hk : k = i
    · subst hk; simp [he]
    · have h1 := fiber_coordinate_le B 0 ⟨_, hz⟩ k
      simp [Ne.symm hk] at h1
      simp [Ne.symm hk, h1]

theorem Sing.conn_eq {i : Fin 4} {n : ℕ} (h : Sing B i n) {q : Mono}
    (hc : Conn B (Finsupp.single i n) q) : q = Finsupp.single i n := by
  refine hc.induct (fun s => s = Finsupp.single i n) rfl ?_
  rintro s t - rfl hst - ⟨k, h1, h2⟩
  have hk : k = i := by
    by_contra hne; simp [Ne.symm hne] at h1
  subst hk
  rcases h.2.2 t (by rw [← hst, weight_single]) with h0 | h0
  · omega
  · exact h0

theorem Sing.betti {i : Fin 4} {n : ℕ} (h : Sing B i n) : Betti B (n * weights B i) := by
  obtain ⟨q, hq, h0⟩ := h.2.1
  have := betti_of_not_conn (B := B) (u := Finsupp.single i n) (v := q)
    (by rw [weight_single, hq]) (fun hc => by
      have := h.conn_eq hc; rw [this] at h0; simp at h0; have := h.1; omega)
  rwa [weight_single] at this

/-- Two pure critical powers in the same fibre. -/
def Pair (B : Data Gamma) (i j : Fin 4) : Prop :=
  i ≠ j ∧ ∃ m n, Sing B i m ∧ Sing B j n ∧ m * weights B i = n * weights B j

theorem Pair.symm {i j : Fin 4} (h : Pair B i j) : Pair B j i := by
  obtain ⟨hne, m, n, h1, h2, h3⟩ := h; exact ⟨hne.symm, n, m, h2, h1, h3.symm⟩

theorem eq_single_or {q : Mono} (j : Fin 4) :
    q = Finsupp.single j (q j) ∨ ∃ k, k ≠ j ∧ 0 < q k := by
  by_cases h : ∃ k, k ≠ j ∧ 0 < q k
  · exact Or.inr h
  · push Not at h
    left; ext k
    by_cases hk : k = j
    · subst hk; simp
    · have := h k hk; simp [Ne.symm hk]; omega

/-- A critical power faces either a mixed monomial or another critical power. -/
theorem Sing.faces {i : Fin 4} {n : ℕ} (h : Sing B i n) :
    (∃ v j k, weight B v = n * weights B i ∧ j ≠ k ∧ 0 < v j ∧ 0 < v k) ∨ ∃ j, Pair B i j := by
  obtain ⟨q, hq, h0⟩ := h.2.1
  have hpos : 0 < n * weights B i := Nat.mul_pos h.1 (weights_positive B i)
  rcases eq_single_or (q := q) i with h1 | ⟨j, hji, hj⟩
  · rw [h1, h0] at hq; simp at hq; have := weights_positive B i; have := h.1; omega
  · rcases eq_single_or (q := q) j with h1 | ⟨k, hk, hkq⟩
    · have hqj : q j * weights B j = n * weights B i := by
        rw [← hq, h1, weight_single]; simp
      by_cases hs : Sing B j (q j)
      · exact Or.inr ⟨j, hji.symm, n, q j, h, hs, hqj.symm⟩
      · left
        have : ∃ s, weight B s = q j * weights B j ∧ s j ≠ 0 ∧ s ≠ Finsupp.single j (q j) := by
          by_contra hno
          push Not at hno
          refine hs ⟨hj, ⟨Finsupp.single i n, by rw [weight_single, hqj], by simp [hji.symm]⟩, ?_⟩
          intro s hs'
          by_cases h0 : s j = 0
          · exact Or.inl h0
          · exact Or.inr (hno s hs' h0)
        obtain ⟨s, hs1, hs2, hs3⟩ := this
        rcases eq_single_or (q := s) j with h2 | ⟨k, hk, hks⟩
        · exfalso; apply hs3
          have hw : s j * weights B j = q j * weights B j := by
            rw [← hs1]; conv_rhs => rw [h2]
            rw [weight_single]
          rw [h2, Nat.eq_of_mul_eq_mul_right (weights_positive B j) hw]
        · exact ⟨s, k, j, hs1.trans hqj, hk, hks, by omega⟩
    · exact Or.inl ⟨q, k, j, hq, hk, hkq, hj⟩

/-- A variable of load one is omitted by only one Betti degree. -/
theorem omit_unique_of_load {i : Fin 4} {d e : ℕ} (hl : internalLoad B i = 1) (hd : Betti B d) (he : Betti B e)
    (h1 : Avoid B i d) (h2 : Avoid B i e) : d = e := by
  classical
  by_contra hne
  rw [internalLoad_eq_sum] at hl
  have hsub : ({d, e} : Finset ℕ) ⊆ bettiDegrees B := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simpa [mem_bettiDegrees]
  have hle := Finset.sum_le_sum_of_subset (f := fun d =>
    if i ∉ fiberVariables B d then componentCount B d - 1 else 0) hsub
  have nv : ∀ {d}, Avoid B i d → i ∉ fiberVariables B d := by
    intro d h hm
    obtain ⟨u, hu⟩ := (mem_variables B d i).1 hm
    have := h u.val u.property; omega
  rw [hl, Finset.sum_pair hne] at hle
  simp only [nv h1, nv h2, not_false_eq_true, ite_true] at hle
  unfold Betti at hd he
  omega

section shapes
variable (hpos : ∀ i, 0 < internalLoad B i)
include hpos

theorem two_components {u v s : Mono} (h1 : weight B u = weight B v)
    (h2 : weight B u = weight B s) (hn : ¬ Conn B u v) : Conn B u s ∨ Conn B v s := by
  obtain ⟨C, E, -, hall, -⟩ := L4A.equality_two_components B hpos _ (betti_of_not_conn h1 hn)
  rw [conn_iff_component (d := weight B u) ⟨u, rfl⟩ ⟨v, h1.symm⟩] at hn
  rw [conn_iff_component (d := weight B u) ⟨u, rfl⟩ ⟨s, h2.symm⟩,
    conn_iff_component (d := weight B u) ⟨v, h1.symm⟩ ⟨s, h2.symm⟩]
  have a := hall ((fiberGraph B (weight B u)).connectedComponentMk ⟨u, rfl⟩)
  have b := hall ((fiberGraph B (weight B u)).connectedComponentMk ⟨v, h1.symm⟩)
  have c := hall ((fiberGraph B (weight B u)).connectedComponentMk ⟨s, h2.symm⟩)
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> simp_all

/-- Components of disconnected fibres involve at most two variables. -/
theorem small {u v : Mono} (h : weight B u = weight B v) (hn : ¬ Conn B u v)
    {s t r : Mono} (hs : Conn B u s) (ht : Conn B u t) (hr : Conn B u r)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 < s i) (hj : 0 < t j) (hk : 0 < r k) : False := by
  classical
  have hle := L4A.componentSupport_card_le_two B hpos _ (betti_of_not_conn h hn)
    ((fiberGraph B (weight B u)).connectedComponentMk ⟨u, rfl⟩)
  have mem : ∀ {m : Mono} {l : Fin 4}, Conn B u m → 0 < m l → l ∈ componentSupport B (weight B u)
      ((fiberGraph B (weight B u)).connectedComponentMk ⟨u, rfl⟩) := by
    intro m l hc hl
    refine (mem_componentSupport _ _ _ _).2 ⟨⟨m, hc.weight_eq.symm⟩, ?_, hl⟩
    exact ((conn_iff_component ⟨u, rfl⟩ ⟨m, hc.weight_eq.symm⟩).1 hc).symm
  have hsub : ({i, j, k} : Finset (Fin 4)) ⊆ componentSupport B (weight B u)
      ((fiberGraph B (weight B u)).connectedComponentMk ⟨u, rfl⟩) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact mem hs hi
    · exact mem ht hj
    · exact mem hr hk
  have := Finset.card_le_card hsub
  rw [Finset.card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩] at this
  omega

/-- A component on two variables has a monomial using both. -/
theorem mixed {u v : Mono} (h : weight B u = weight B v) (hn : ¬ Conn B u v)
    {s t : Mono} (hs : Conn B u s) (ht : Conn B u t) {i j : Fin 4} (hij : i ≠ j)
    (hi : 0 < s i) (hj : 0 < t j) : ∃ m, Conn B u m ∧ 0 < m i ∧ 0 < m j := by
  by_contra hno
  push Not at hno
  have h0 := hno s hs hi
  have : t j = 0 := by
    refine (hs.symm.trans ht).induct (fun m => m j = 0) (by omega) ?_
    rintro p q hsp hp hpq - ⟨k, h1, h2⟩
    have hq : Conn B u q := (hs.trans hsp).trans (Conn.of_shared hpq k h1 h2)
    by_contra hne
    have hkj : k ≠ j := by rintro rfl; omega
    by_cases hki : k = i
    · subst hki; exact hne (by have := hno q hq h2; omega)
    · exact small hpos h hn hs ht hq hij (Ne.symm hki) (Ne.symm hkj) hi hj h2
  omega

/-- Each variable is omitted by only one Betti degree. -/
theorem omit_unique {i : Fin 4} {d e : ℕ} (hd : Betti B d) (he : Betti B e)
    (h1 : Avoid B i d) (h2 : Avoid B i e) : d = e :=
  omit_unique_of_load (L4A.positive_load_eq_one B hpos i) hd he h1 h2

theorem pair_fibre {i j : Fin 4} {m n : ℕ} (hij : i ≠ j) (h1 : Sing B i m) (h2 : Sing B j n)
    (h : m * weights B i = n * weights B j) {q : Mono} (hq : weight B q = m * weights B i) :
    q = Finsupp.single i m ∨ q = Finsupp.single j n := by
  have hn : ¬ Conn B (Finsupp.single i m) (Finsupp.single j n) := by
    intro hc
    have := DFunLike.congr_fun (h1.conn_eq hc) i
    simp [hij.symm] at this; have := h1.1; omega
  rcases two_components hpos (s := q) (by simp only [weight_single, h])
    (by rw [weight_single, hq]) hn with h | h
  · exact Or.inl (h1.conn_eq h)
  · exact Or.inr (h2.conn_eq h)

end shapes
end NSShort
