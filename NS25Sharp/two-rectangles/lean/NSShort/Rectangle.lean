import NSShort.Corner

/-! # Equal heights when all loads are positive -/
noncomputable section
namespace NSShort.Tie
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame}
  {a b c : ℕ} (T : Tie B F a b c)
include T

/-- The critical arrows in the all-positive case force the pure z-power
to face a monomial using x. Hence the second rectangle keeps its height. -/
theorem no_loss (hpos : ∀ i, 0 < internalLoad B i)
    (hsx : Sing B F.x a)
    (branch : (0 < c ∧ ∀ i j, ¬ Pair B i j) ∨ (c = 0 ∧ Pair B F.w F.z))
    (hW : (Wrap B F a).Subsingleton) {m : ℕ}
    (hp : (0, b + m, c) ∈ Wrap B F a) (hm : 0 < m) :
    c + height B F a ≤ zLimit B F := by
  obtain ⟨_,hcL,hL⟩ := T.height_bounds
  rcases branch with ⟨hc,hno⟩ | ⟨hc,_⟩
  case inr => omega
  have ha := T.ha
  have hb := T.hb
  have he := T.heq
  obtain ⟨r,i,j,σ,heq,hr,_,_,_,hs,hw⟩ := T.wrap_sing hp hc
  simp only [Prod.mk.injEq] at heq
  obtain rfl : j = 0 := by omega
  have hi : 0 < i := by omega
  have hg : (0,0,zLimit B F) ∈ MinGen (J B F) := by
    refine ⟨(zLimit_iff _).mpr le_rfl,?_⟩
    intro p q d hp' hq hd h
    simp only at hp' hq hd
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    rw [le_antisymm hd ((zLimit_iff _).mp h)]
  have away : ∀ s, Conn B (F.tri (0,0,zLimit B F)) s → s F.w = 0 := by
    intro s hs'
    by_contra hn
    have hw' := hW ⟨hg,ha,s,hs',by omega⟩ hp
    simp at hw'
    omega
  obtain ⟨q,hq,hqw⟩ := (J_iff_tri _).mp hg.1
  obtain ⟨s,hs',hsx'⟩ := T.opposite hpos hsx hc hno hr hi hs hw (by omega) hq hqw away
  have hnc : ¬ Conn B q (F.tri (0,0,zLimit B F)) :=
    fun h => by have := away _ h.symm; omega
  obtain ⟨t,ht,htw,htx⟩ := mixed hpos hq hnc (.refl B _) hs' F.wx hqw hsx'
  have eq := F.weight_eq B t
  rw [← ht.weight_eq,hq,weight_tri] at eq
  simp only at eq
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_lt htx
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hcL.le
  rw [hl,hd] at eq
  rw [hk] at he
  have hv : J B F (a-1) 0 d := by
    rw [hk,Nat.add_sub_cancel]
    exact J_mk (t F.w) l (t F.y+b) (t F.z) htw (by linarith)
  have := (height_iff d).mp hv
  omega

/-- The unique wrap is oriented along y. At a mixed tie the critical
powers have no pure pair. At a pure tie the pivot is paired with z.
The two slices have exactly the same ideal of exponent pairs. -/
theorem top_slice (hpos : ∀ i, 0 < internalLoad B i)
    (hsx : Sing B F.x a)
    (branch : (0 < c ∧ ∀ i j, ¬ Pair B i j) ∨ (c = 0 ∧ Pair B F.w F.z))
    (hW : (Wrap B F a).Subsingleton) {m : ℕ}
    (hp : (0, b + m, c) ∈ Wrap B F a) (hm : 0 < m) (u v : ℕ) :
    Ini B F a (a-1) u v ↔ Ini B F a 0 (b+u) (c+v) := by
  have hcase := branch.imp And.left And.right
  have hl := T.no_loss hpos hsx branch hW hp hm
  have h := T.two_rectangles hcase hW hp hm (T.full_empty hpos) u v
  rw [h.1,h.2.1,h.2.2,min_eq_left (show height B F a ≤ zLimit B F - c by omega)]

/-- Every maximal standard monomial on the top slice is extra. -/
theorem top_extra (hpos : ∀ i, 0 < internalLoad B i)
    (hsx : Sing B F.x a)
    (branch : (0 < c ∧ ∀ i j, ¬ Pair B i j) ∨ (c = 0 ∧ Pair B F.w F.z))
    (hW : (Wrap B F a).Subsingleton) {m : ℕ}
    (hp : (0, b + m, c) ∈ Wrap B F a) (hm : 0 < m) (u v : ℕ)
    (h : (a-1,u,v) ∈ Soc (Ini B F a)) :
    (a-1,u,v) ∉ TrueSoc B F (Ini B F a) := by
  exact (T.extra_iff h).mpr ⟨rfl, fun ht => h.1 ((T.top_slice hpos hsx branch hW hp hm u v).mpr ht)⟩

/-- Exact identification, stronger than the existence of an extra point. -/
theorem extra_eq_corners (hpos : ∀ i, 0 < internalLoad B i)
    (hsx : Sing B F.x a)
    (branch : (0 < c ∧ ∀ i j, ¬ Pair B i j) ∨ (c = 0 ∧ Pair B F.w F.z))
    (hW : (Wrap B F a).Subsingleton) {m : ℕ}
    (hp : (0, b + m, c) ∈ Wrap B F a) (hm : 0 < m) :
    Soc (Ini B F a) \ TrueSoc B F (Ini B F a) =
      (fun s : ℕ × ℕ => (a-1,s)) '' Corners B F a := by
  ext ⟨r,u,v⟩
  constructor
  · rintro ⟨hs,hn⟩
    obtain rfl := ((T.extra_iff hs).mp hn).1
    exact ⟨(u,v), (T.corner_iff u v).mpr hs, rfl⟩
  · rintro ⟨⟨u,v⟩,hs,he⟩
    rw [← he]
    have h := (T.corner_iff u v).mp hs
    exact ⟨h, T.top_extra hpos hsx branch hW hp hm u v h⟩

theorem rectangular (hpos : ∀ i, 0 < internalLoad B i)
    (hsx : Sing B F.x a)
    (branch : (0 < c ∧ ∀ i j, ¬ Pair B i j) ∨ (c = 0 ∧ Pair B F.w F.z))
    (hW : (Wrap B F a).Subsingleton) {m : ℕ}
    (hp : (0, b + m, c) ∈ Wrap B F a) (hm : 0 < m) (u v : ℕ) :
    SliceIdeal B F a u v ↔ SliceIdeal B F a u 0 ∨ SliceIdeal B F a 0 v := by
  have ht (i j : ℕ) : SliceIdeal B F a i j ↔
      m ≤ i ∨ min (height B F a) (zLimit B F - c) ≤ j :=
    (T.top_ideal i j).symm.trans ((T.top_slice hpos hsx branch hW hp hm i j).trans
      (T.shifted_rectangle (branch.imp And.left And.right) hW hp hm i j))
  rw [ht,ht,ht]
  have hh := T.height_bounds
  omega

/-- A nonempty finite rectangular staircase has exactly one corner. -/
theorem one_corner (hrect : ∀ u v,
    SliceIdeal B F a u v ↔ SliceIdeal B F a u 0 ∨ SliceIdeal B F a 0 v) :
    (Corners B F a).ncard = 1 := by
  classical
  have ha := T.ha
  have up : ∀ {u v i j}, u ≤ i → v ≤ j → SliceIdeal B F a u v → SliceIdeal B F a i j := by
    rintro u v i j hu hv ⟨r,k,l,hg,hr,hw,hk,hl⟩
    exact ⟨r,k,l,hg,hr,hw,hk.trans hu,hl.trans hv⟩
  have h0 : ¬ SliceIdeal B F a 0 0 := by
    intro h
    have hj : J B F (a-1) 0 0 := Or.resolve_right ((T.top_ideal 0 0).mpr h) (by omega)
    exact T.avoid (J_up _ _ _ _ _ _ (by omega) le_rfl le_rfl hj)
  have hy : ∃ u, SliceIdeal B F a u 0 :=
    ⟨_, (T.top_ideal _ _).mp (Or.inl (J_up _ _ _ _ _ _ (Nat.zero_le _) le_rfl le_rfl J_pure_y))⟩
  have hz : ∃ v, SliceIdeal B F a 0 v :=
    ⟨_, (T.top_ideal _ _).mp (Or.inl (J_up _ _ _ _ _ _ (Nat.zero_le _) le_rfl le_rfl J_pure_z))⟩
  have hy' : 0 < Nat.find hy := by
    have h := Nat.find_spec hy
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn] at h
    exact h0 h
  have hz' : 0 < Nat.find hz := by
    have h := Nat.find_spec hz
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn] at h
    exact h0 h
  have hshape (u v : ℕ) : SliceIdeal B F a u v ↔ Nat.find hy ≤ u ∨ Nat.find hz ≤ v := by
    rw [hrect]
    exact or_congr ⟨Nat.find_min' hy, fun h => up h le_rfl (Nat.find_spec hy)⟩
      ⟨Nat.find_min' hz, fun h => up le_rfl h (Nat.find_spec hz)⟩
  have hc : Corners B F a = {(Nat.find hy - 1,Nat.find hz - 1)} := by
    ext ⟨u,v⟩
    simp only [Corners,Set.mem_ofPred_eq,Set.mem_singleton_iff,Prod.mk.injEq]
    rw [hshape u v, hshape (u+1) v, hshape u (v+1)]
    omega
  rw [hc,Set.ncard_singleton]

/-- For one surviving wrap the unique corner gives exactly N = 1. -/
theorem wrapped_gap (hpos : ∀ i, 0 < internalLoad B i)
    (hsx : Sing B F.x a)
    (branch : (0 < c ∧ ∀ i j, ¬ Pair B i j) ∨ (c = 0 ∧ Pair B F.w F.z))
    (hW : (Wrap B F a).Subsingleton) {m : ℕ}
    (hp : (0, b + m, c) ∈ Wrap B F a) (hm : 0 < m) :
    (Presentation.rho Gamma : ℤ) - 1 - Gamma.asRelativeIdeal.idealType =
      (unusedTags (Ini B F a) : ℤ) + 1 ∧
      (Soc (Ini B F a) \ TrueSoc B F (Ini B F a)).ncard = 1 := by
  have hcase := branch.imp And.left And.right
  have hl := T.no_loss hpos hsx branch hW hp hm
  have hg := T.gap_by_height hcase hW hp hm (T.full_empty hpos)
  have hn := T.corner_count hcase hW hp hm (T.full_empty hpos)
  simp only [hl, ↓reduceIte] at hg hn
  exact ⟨hg,hn⟩

/-- For positive loads, all four ideals in the original slice lemma have the same exponent pairs. -/
theorem slice_rectangle (hpos : ∀ i, 0 < internalLoad B i)
    (hsx : Sing B F.x a)
    (branch : (0 < c ∧ ∀ i j, ¬ Pair B i j) ∨ (c = 0 ∧ Pair B F.w F.z))
    (hW : (Wrap B F a).Subsingleton) {m : ℕ}
    (hp : (0, b + m, c) ∈ Wrap B F a) (hm : 0 < m) :
    ∃ h : ℕ, 0 < h ∧ ∀ u d : ℕ,
      (Ini B F a (a-1) u d ↔ SliceIdeal B F a u d) ∧
      (SliceIdeal B F a u d ↔ Ini B F a 0 (b+u) (c+d)) ∧
      (SliceIdeal B F a u d ↔ m ≤ u ∨ h ≤ d) := by
  refine ⟨height B F a,T.height_bounds.1,fun u d => ?_⟩
  obtain ⟨h1,h2,-⟩ := T.two_rectangles (branch.imp And.left And.right) hW hp hm
    (T.full_empty hpos) u d
  exact ⟨h1,h1.symm.trans (T.top_slice hpos hsx branch hW hp hm u d),h2⟩

end NSShort.Tie
