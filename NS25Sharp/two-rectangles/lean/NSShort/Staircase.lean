import Mathlib

/-!
# Birth-height bound for up-closed subsets of ℕ³

`I` is an up-closed predicate on exponent triples.  Maximal standard points are
counted by minimal elements of `I`, with one extra tag for each minimal element
with three positive coordinates.
-/

namespace NSShort

abbrev Triple := ℕ × ℕ × ℕ

/-- Maximal points outside `I`. -/
def Soc (I : ℕ → ℕ → ℕ → Prop) : Set Triple :=
  {p | ¬ I p.1 p.2.1 p.2.2 ∧ I (p.1 + 1) p.2.1 p.2.2 ∧
    I p.1 (p.2.1 + 1) p.2.2 ∧ I p.1 p.2.1 (p.2.2 + 1)}

/-- Minimal points of `I`. -/
def MinGen (I : ℕ → ℕ → ℕ → Prop) : Set Triple :=
  {p | I p.1 p.2.1 p.2.2 ∧
    ∀ a b c, a ≤ p.1 → b ≤ p.2.1 → c ≤ p.2.2 → I a b c → (a, b, c) = p}

/-- Minimal points with three positive coordinates. -/
def FullGen (I : ℕ → ℕ → ℕ → Prop) : Set Triple :=
  {p | p ∈ MinGen I ∧ 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2}

def UpClosed (I : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c a' b' c', a ≤ a' → b ≤ b' → c ≤ c' → I a b c → I a' b' c'

theorem exists_minGen_le {I : ℕ → ℕ → ℕ → Prop} (a b c : ℕ) (h : I a b c) :
    ∃ p ∈ MinGen I, p.1 ≤ a ∧ p.2.1 ≤ b ∧ p.2.2 ≤ c := by
  induction hn : a + b + c using Nat.strong_induction_on generalizing a b c with
  | _ n ih =>
    by_cases hm : (a, b, c) ∈ MinGen I
    · exact ⟨_, hm, le_rfl, le_rfl, le_rfl⟩
    · simp only [MinGen, Set.mem_ofPred_eq, not_and, not_forall] at hm
      obtain ⟨a', b', c', ha, hb, hc, hI, hne⟩ := hm h
      have hlt : a' + b' + c' < n := by
        by_contra hge
        apply hne
        have h1 : a' = a := by omega
        have h2 : b' = b := by omega
        have h3 : c' = c := by omega
        rw [h1, h2, h3]
      obtain ⟨p, hp, h1, h2, h3⟩ := ih _ hlt a' b' c' hI rfl
      exact ⟨p, hp, h1.trans ha, h2.trans hb, h3.trans hc⟩

/-- The tag of a maximal standard point: a direction together with a minimal element. -/
theorem exists_tag {I : ℕ → ℕ → ℕ → Prop} (hI : UpClosed I) (p : Triple) (hp : p ∈ Soc I) :
    ∃ (t : Bool × Triple), t.2 ∈ MinGen I ∧
      (¬ I p.1 p.2.1 t.2.2.2 ∧ I (p.1 + 1) p.2.1 t.2.2.2 ∧ I p.1 (p.2.1 + 1) t.2.2.2) ∧
      (t.1 = true → t.2.1 = p.1 + 1) ∧
      (t.1 = false → t.2.2.1 = p.2.1 + 1 ∧ 0 < t.2.2.2) := by
  classical
  obtain ⟨h0, hx, hy, hz⟩ := hp
  have hex : ∃ b, I (p.1 + 1) p.2.1 b ∧ I p.1 (p.2.1 + 1) b := ⟨_, hx, hy⟩
  obtain ⟨hbx, hby⟩ := Nat.find_spec hex
  have hble : Nat.find hex ≤ p.2.2 := Nat.find_min' hex ⟨hx, hy⟩
  have hmin : ∀ c < Nat.find hex, ¬ (I (p.1 + 1) p.2.1 c ∧ I p.1 (p.2.1 + 1) c) :=
    fun c hc => Nat.find_min hex hc
  generalize Nat.find hex = b at *
  have hst : ¬ I p.1 p.2.1 b := fun h => h0 (hI _ _ _ _ _ _ le_rfl le_rfl hble h)
  -- choose the direction
  by_cases hdir : b = 0 ∨ ¬ I (p.1 + 1) p.2.1 (b - 1)
  · obtain ⟨g, hg, g1, g2, g3⟩ := exists_minGen_le _ _ _ hbx
    have e1 : g.1 = p.1 + 1 := by
      by_contra hne
      exact hst (hI _ _ _ _ _ _ (by omega) g2 g3 hg.1)
    have e3 : g.2.2 = b := by
      by_contra hne
      rcases hdir with h | h
      · omega
      · exact h (hI _ _ _ _ _ _ g1 g2 (by omega) hg.1)
    refine ⟨(true, g), hg, ?_, fun _ => e1, by simp⟩
    simp only [e3]; exact ⟨hst, hbx, hby⟩
  · push Not at hdir
    obtain ⟨hb0, hIx⟩ := hdir
    have hIy : ¬ I p.1 (p.2.1 + 1) (b - 1) := fun h => hmin (b - 1) (by omega) ⟨hIx, h⟩
    obtain ⟨g, hg, g1, g2, g3⟩ := exists_minGen_le _ _ _ hby
    have e2 : g.2.1 = p.2.1 + 1 := by
      by_contra hne
      exact hst (hI _ _ _ _ _ _ g1 (by omega) g3 hg.1)
    have e3 : g.2.2 = b := by
      by_contra hne
      exact hIy (hI _ _ _ _ _ _ g1 g2 (by omega) hg.1)
    refine ⟨(false, g), hg, ?_, by simp, fun _ => ⟨e2, by simp only [e3]; omega⟩⟩
    simp only [e3]; exact ⟨hst, hbx, hby⟩

/-- A minimal generator may carry an x-tag, a y-tag, or both. -/
def Tags (I : ℕ → ℕ → ℕ → Prop) : Set (Bool × Triple) :=
  {t | t.2 ∈ MinGen I ∧ (t.1 = true → 0 < t.2.1) ∧
    (t.1 = false → 0 < t.2.2.1 ∧ 0 < t.2.2.2)}

/-- The number U, written as a difference of finite counts. -/
noncomputable def unusedTags (I : ℕ → ℕ → ℕ → Prop) : ℕ :=
  (MinGen I).ncard + (FullGen I).ncard - ((Soc I).ncard + 2)

/-- Distinct minimal generators cannot be comparable. -/
theorem pure_unique {I : ℕ → ℕ → ℕ → Prop} {g g' : Triple}
    (hg : g ∈ MinGen I) (hg' : g' ∈ MinGen I) (hx : g.1 = 0) (hx' : g'.1 = 0)
    (hh : g.2.1 = g'.2.1 ∨ g.2.2 = g'.2.2) : g = g' := by
  by_cases h : g.2.1 ≤ g'.2.1 ∧ g.2.2 ≤ g'.2.2
  · exact hg'.2 _ _ _ (by omega) h.1 h.2 hg.1
  · exact (hg.2 _ _ _ (by omega) (by omega) (by omega) hg'.1).symm

/-- The tag set has exactly μ + q − 2 elements, and U counts the unused tags. -/
theorem staircase_tags {I : ℕ → ℕ → ℕ → Prop} (hI : UpClosed I) (h0 : ¬ I 0 0 0)
    (hy : ∃ n, I 0 n 0) (hz : ∃ n, I 0 0 n) (hfin : (MinGen I).Finite) :
    (Tags I).Finite ∧ (Tags I).ncard + 2 = (MinGen I).ncard + (FullGen I).ncard ∧
      ∃ f : Triple → Bool × Triple, Set.MapsTo f (Soc I) (Tags I) ∧ Set.InjOn f (Soc I) ∧
        (Tags I \ f '' Soc I).ncard = unusedTags I := by
  classical
  choose! f hf using fun p (hp : p ∈ Soc I) => exists_tag hI p hp
  have hinj : Set.InjOn f (Soc I) := by
    intro p hp q hq he
    obtain ⟨-, ⟨p0, px, py⟩, pt, pf⟩ := hf p hp
    obtain ⟨-, ⟨q0, qx, qy⟩, qt, qf⟩ := hf q hq
    rw [he] at p0 px py pt pf
    have key : p.1 = q.1 ∧ p.2.1 = q.2.1 := by
      cases hb : (f q).1
      · have h2 : p.2.1 = q.2.1 := by have := pf hb; have := qf hb; omega
        refine ⟨?_, h2⟩
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact q0 (hI _ _ _ _ _ _ (by omega) (by omega) le_rfl px)
        · exact p0 (hI _ _ _ _ _ _ (by omega) (by omega) le_rfl qx)
      · have h1 : p.1 = q.1 := by have := pt hb; have := qt hb; omega
        refine ⟨h1, ?_⟩
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact q0 (hI _ _ _ _ _ _ (by omega) (by omega) le_rfl py)
        · exact p0 (hI _ _ _ _ _ _ (by omega) (by omega) le_rfl qy)
    have h3 : p.2.2 = q.2.2 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hq.1 (hI _ _ _ _ _ _ (by omega) (by omega) (by omega) hp.2.2.2)
      · exact hp.1 (hI _ _ _ _ _ _ (by omega) (by omega) (by omega) hq.2.2.2)
    exact Prod.ext key.1 (Prod.ext key.2 h3)
  -- the two pure generators receive no tag
  obtain ⟨n, hn⟩ := hy
  obtain ⟨m, hm⟩ := hz
  obtain ⟨gy, hgy, y1, y2, y3⟩ := exists_minGen_le _ _ _ hn
  obtain ⟨gz, hgz, z1, z2, z3⟩ := exists_minGen_le _ _ _ hm
  have hyz : gy ≠ gz := by
    intro h
    apply h0
    have := hgy.1
    rw [h] at y3 y1 this
    exact hI _ _ _ _ _ _ z1 z2 y3 this
  let Main : Set (Bool × Triple) := (fun g => (decide (0 < g.1), g)) '' (MinGen I \ {gy, gz})
  let Extra : Set (Bool × Triple) := (fun g => (false, g)) '' FullGen I
  have hfullfin : (FullGen I).Finite := hfin.subset fun p hp => hp.1
  have hMfin : Main.Finite := (hfin.sdiff).image _
  have hEfin : Extra.Finite := hfullfin.image _
  have hmaps : ∀ p ∈ Soc I, f p ∈ Main ∪ Extra := by
    intro p hp
    obtain ⟨hg, -, ht, hff⟩ := hf p hp
    cases hb : (f p).1
    · obtain ⟨e2, e3⟩ := hff hb
      by_cases hx : 0 < (f p).2.1
      · right
        exact ⟨(f p).2, ⟨hg, hx, by omega, e3⟩, Prod.ext hb.symm rfl⟩
      · left
        refine ⟨(f p).2, ⟨hg, ?_⟩, Prod.ext (by simp [hx, hb]) rfl⟩
        rintro (h | h) <;> rw [h] at e2 e3 <;> omega
    · have e1 := ht hb
      left
      refine ⟨(f p).2, ⟨hg, ?_⟩, Prod.ext (by simp [e1, hb]) rfl⟩
      rintro (h | h) <;> rw [h] at e1 <;> omega
  have hUfin := hMfin.union hEfin
  have htag : Main ∪ Extra = Tags I := by
    ext t
    constructor
    · rintro (⟨g, ⟨hg, hng⟩, rfl⟩ | ⟨g, hg, rfl⟩)
      · refine ⟨hg, by simp, ?_⟩
        simp only [decide_eq_false_iff_not]
        intro hx
        constructor
        · by_contra h
          exact hng (Or.inr (pure_unique hg hgz (by omega) (by omega) (Or.inl (by omega))))
        · by_contra h
          exact hng (Or.inl (pure_unique hg hgy (by omega) (by omega) (Or.inr (by omega))))
      · exact ⟨hg.1, by simp, fun _ => hg.2.2⟩
    · rintro ⟨hg, ht, hf'⟩
      cases hb : t.1
      · obtain ⟨hy', hz'⟩ := hf' hb
        by_cases hx : 0 < t.2.1
        · exact Or.inr ⟨t.2, ⟨hg, hx, hy', hz'⟩, Prod.ext hb.symm rfl⟩
        · left
          refine ⟨t.2, ⟨hg, ?_⟩, Prod.ext (by simp [hx, hb]) rfl⟩
          rintro (h | h) <;> rw [h] at hy' hz' <;> omega
      · have hx := ht hb
        left
        refine ⟨t.2, ⟨hg, ?_⟩, Prod.ext (by simp [hx, hb]) rfl⟩
        rintro (h | h) <;> rw [h] at hx <;> omega
  have hd : Disjoint Main Extra := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨g, -, rfl⟩ ⟨g', hg', he⟩
    obtain rfl : g' = g := congrArg Prod.snd he
    have : false = decide (0 < g'.1) := congrArg Prod.fst he
    simp [hg'.2.1] at this
  have hcard : (Main ∪ Extra).ncard + 2 = (MinGen I).ncard + (FullGen I).ncard := by
    have hpair : (MinGen I \ {gy, gz}).ncard + 2 = (MinGen I).ncard := by
      rw [← Set.ncard_pair hyz]
      exact Set.ncard_sdiff_add_ncard_of_subset
        (by rintro x (rfl | rfl) <;> assumption) hfin
    rw [Set.ncard_union_eq hd hMfin hEfin]
    unfold Main Extra
    rw [Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    omega
  rw [← htag]
  refine ⟨hUfin, hcard, f, hmaps, hinj, ?_⟩
  have hused : f '' Soc I ⊆ Main ∪ Extra := by
    rintro _ ⟨p,hp,rfl⟩
    exact hmaps p hp
  have h := Set.ncard_sdiff_add_ncard_of_subset hused hUfin
  rw [hinj.ncard_image] at h
  unfold unusedTags
  omega

/-- Birth-height staircase bound. -/
theorem staircase_bound {I : ℕ → ℕ → ℕ → Prop} (hI : UpClosed I) (h0 : ¬ I 0 0 0)
    (hy : ∃ n, I 0 n 0) (hz : ∃ n, I 0 0 n) (hfin : (MinGen I).Finite) :
    (Soc I).Finite ∧ (Soc I).ncard + 2 ≤ (MinGen I).ncard + (FullGen I).ncard := by
  obtain ⟨hfin', hcard, f, hmaps, hinj, -⟩ := staircase_tags hI h0 hy hz hfin
  have := Set.ncard_le_ncard_of_injOn f hmaps hinj hfin'
  exact ⟨Set.Finite.of_injOn hmaps hinj hfin', by omega⟩

end NSShort
