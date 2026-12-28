import NSShort.Conn
import NSShort.Staircase

/-!
# Cutting at a pivot

A `Frame` names the pivot `w` and the other variables `x, y, z`.  The predicate
`J` on exponent triples says that the weight of `x^a y^b z^c` has a factorization
using `w`.
-/

noncomputable section
namespace NSShort
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup}

structure Frame where
  (w x y z : Fin 4)
  (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)

namespace Frame

theorem all (F : Frame) (i : Fin 4) : i = F.w ∨ i = F.x ∨ i = F.y ∨ i = F.z := by
  obtain ⟨w, x, y, z, h1, h2, h3, h4, h5, h6⟩ := F
  dsimp only; decide +revert

/-- Interchange `y` and `z`. -/
def swap (F : Frame) : Frame := ⟨F.w, F.x, F.z, F.y, F.wx, F.wz, F.wy, F.xz, F.xy, F.yz.symm⟩

def mk' (F : Frame) (p q r s : ℕ) : Mono :=
  Finsupp.equivFunOnFinite.symm
    (fun i => if i = F.w then p else if i = F.x then q else if i = F.y then r else s)

variable (F : Frame) (p q r s : ℕ)
@[simp] theorem mk_w : F.mk' p q r s F.w = p := by simp [mk']
@[simp] theorem mk_x : F.mk' p q r s F.x = q := by simp [mk', F.wx.symm]
@[simp] theorem mk_y : F.mk' p q r s F.y = r := by simp [mk', F.wy.symm, F.xy.symm]
@[simp] theorem mk_z : F.mk' p q r s F.z = s := by
  simp [mk', F.wz.symm, F.xz.symm, F.yz.symm]

theorem ext {u v : Mono} (hw : u F.w = v F.w) (hx : u F.x = v F.x) (hy : u F.y = v F.y)
    (hz : u F.z = v F.z) : u = v := by
  ext i; rcases F.all i with rfl | rfl | rfl | rfl <;> assumption

theorem eq_mk (u : Mono) : u = F.mk' (u F.w) (u F.x) (u F.y) (u F.z) := by
  apply F.ext <;> simp

theorem weight_eq (B : Data Gamma) (u : Mono) : weight B u =
    u F.w * weights B F.w + u F.x * weights B F.x + u F.y * weights B F.y +
      u F.z * weights B F.z := by
  have hu : (Finset.univ : Finset (Fin 4)) = {F.w, F.x, F.y, F.z} := by
    ext i; simpa using F.all i
  rw [weight_eq_sum, hu, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · ring
  · simpa using F.yz
  · simpa using ⟨F.xy, F.xz⟩
  · simpa using ⟨F.wx, F.wy, F.wz⟩

theorem weight_mk (B : Data Gamma) : weight B (F.mk' p q r s) =
    p * weights B F.w + q * weights B F.x + r * weights B F.y + s * weights B F.z := by
  rw [F.weight_eq]; simp

end Frame

/-- The weight of `x^a y^b z^c` has a factorization using the pivot. -/
def J (B : Data Gamma) (F : Frame) (a b c : ℕ) : Prop :=
  ∃ u, weight B u = a * weights B F.x + b * weights B F.y + c * weights B F.z ∧ 0 < u F.w

section
variable {B : Data Gamma} {F : Frame}

theorem J_mk {a b c : ℕ} (p q r s : ℕ) (hp : 0 < p)
    (h : p * weights B F.w + q * weights B F.x + r * weights B F.y + s * weights B F.z =
      a * weights B F.x + b * weights B F.y + c * weights B F.z) : J B F a b c :=
  ⟨F.mk' p q r s, by rw [F.weight_mk, h], by simpa⟩

theorem J_coords {a b c : ℕ} (h : J B F a b c) : ∃ p q r s, 0 < p ∧
    p * weights B F.w + q * weights B F.x + r * weights B F.y + s * weights B F.z =
      a * weights B F.x + b * weights B F.y + c * weights B F.z := by
  obtain ⟨u, hu, h0⟩ := h
  exact ⟨_, _, _, _, h0, (F.weight_eq B u).symm.trans hu⟩

theorem J_congr {a b c a' b' c' : ℕ}
    (h : a * weights B F.x + b * weights B F.y + c * weights B F.z =
      a' * weights B F.x + b' * weights B F.y + c' * weights B F.z)
    (hJ : J B F a b c) : J B F a' b' c' := by
  obtain ⟨u, hu, h0⟩ := hJ; exact ⟨u, hu.trans h, h0⟩

theorem J_up : UpClosed (J B F) := by
  intro a b c a' b' c' ha hb hc h
  obtain ⟨p, q, r, s, hp, h⟩ := J_coords h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  exact J_mk p (q + i) (r + j) (s + k) hp (by linarith)

theorem J_zero : ¬ J B F 0 0 0 := by
  rintro ⟨u, hu, h0⟩
  have := weights_positive B F.w
  rw [F.weight_eq] at hu
  have : 0 < u F.w * weights B F.w := Nat.mul_pos h0 this
  omega

theorem J_pure_y : J B F 0 (weights B F.w) 0 :=
  J_mk (weights B F.y) 0 0 0 (weights_positive B _) (by ring)
theorem J_pure_z : J B F 0 0 (weights B F.w) :=
  J_mk (weights B F.z) 0 0 0 (weights_positive B _) (by ring)
theorem J_pure_x : J B F (weights B F.w) 0 0 :=
  J_mk (weights B F.x) 0 0 0 (weights_positive B _) (by ring)

theorem J_swap {a b c : ℕ} : J B F.swap a b c ↔ J B F a c b := by
  constructor <;> rintro ⟨u, hu, h0⟩ <;> exact ⟨u, by simp only [Frame.swap] at *; omega, h0⟩

theorem not_J_iff_avoid {a b c : ℕ} : ¬ J B F a b c ↔ Avoid B F.w (weight B (F.mk' 0 a b c)) := by
  simp only [J, Avoid, F.weight_mk, zero_mul, zero_add, not_exists, not_and]
  exact ⟨fun h u hu => by have := h u hu; omega, fun h u hu => by have := h u hu; omega⟩

/-- Maximal standard points of `I` whose three neighbours all lie in `J`. -/
def TrueSoc (B : Data Gamma) (F : Frame) (I : ℕ → ℕ → ℕ → Prop) : Set Triple :=
  {p | p ∈ Soc I ∧ J B F (p.1 + 1) p.2.1 p.2.2 ∧ J B F p.1 (p.2.1 + 1) p.2.2 ∧
    J B F p.1 p.2.1 (p.2.2 + 1)}

/-- The type is bounded by the number of true socle points. -/
theorem type_le (B : Data Gamma) (F : Frame) (I : ℕ → ℕ → ℕ → Prop)
    (hJI : ∀ a b c, J B F a b c → I a b c)
    (hred : ∀ a b c, ¬ J B F a b c → ∃ a' b' c',
      a * weights B F.x + b * weights B F.y + c * weights B F.z =
        a' * weights B F.x + b' * weights B F.y + c' * weights B F.z ∧ ¬ I a' b' c')
    (hfin : (Soc I).Finite) :
    Gamma.asRelativeIdeal.idealType ≤ (TrueSoc B F I).ncard := by
  have hT : (TrueSoc B F I).Finite := hfin.subset fun p hp => hp.1
  rw [← FourGeneratedBridge.natCard_pseudoFrobeniusInt_eq_idealType]
  have key : ∀ f : {f // FourGeneratedBridge.IsPseudoFrobeniusInt Gamma.toAddSubmonoid f},
      ∃ p ∈ TrueSoc B F I, (f.val + weights B F.w : ℤ) =
        ((p.1 * weights B F.x + p.2.1 * weights B F.y + p.2.2 * weights B F.z : ℕ) : ℤ) := by
    rintro ⟨f, hf, hadd⟩
    have mem : ∀ i, weights B i ∈ Gamma.toAddSubmonoid := fun i => (B.family i).property
    have pos := weights_positive B
    obtain ⟨d, hd, hfd⟩ := hadd _ (mem F.w) (pos F.w).ne'
    obtain ⟨u, hu⟩ := fiber_nonempty B ⟨d, hd⟩
    simp only at hu
    have hav : ∀ v, weight B v = d → v F.w = 0 := by
      intro v hv
      by_contra h0
      have := weight_sub_single B v F.w (by omega)
      exact hf ⟨weight B (v - Finsupp.single F.w 1), weight_mem B _, by omega⟩
    have hu0 := hav u hu
    have hue := F.weight_eq B u
    rw [hu0, zero_mul, zero_add, hu] at hue
    have hnJ : ¬ J B F (u F.x) (u F.y) (u F.z) := by
      rintro ⟨v, hv, h0⟩
      have := hav v (by omega)
      omega
    obtain ⟨a, b, c, he, hI⟩ := hred _ _ _ hnJ
    have hn : ∀ i, ∃ v, weight B v = d + weights B i ∧ 0 < v F.w := by
      intro i
      obtain ⟨e, he, hfe⟩ := hadd _ (mem i) (pos i).ne'
      obtain ⟨v, hv⟩ := fiber_nonempty B ⟨e, he⟩
      simp only at hv
      refine ⟨v + Finsupp.single F.w 1, ?_, by simp⟩
      rw [map_add, weight_single]; omega
    have h1 : J B F (a + 1) b c := by
      obtain ⟨v, hv, h0⟩ := hn F.x; exact ⟨v, by rw [hv, add_mul]; omega, h0⟩
    have h2 : J B F a (b + 1) c := by
      obtain ⟨v, hv, h0⟩ := hn F.y; exact ⟨v, by rw [hv, add_mul]; omega, h0⟩
    have h3 : J B F a b (c + 1) := by
      obtain ⟨v, hv, h0⟩ := hn F.z; exact ⟨v, by rw [hv, add_mul]; omega, h0⟩
    refine ⟨(a, b, c), ⟨⟨hI, hJI _ _ _ h1, hJI _ _ _ h2, hJI _ _ _ h3⟩, h1, h2, h3⟩, ?_⟩
    simp only
    omega
  choose g hg hgw using key
  have : Finite (TrueSoc B F I) := hT
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun f => (⟨g f, hg f⟩ : TrueSoc B F I)) ?_
  intro f f' he
  have he : g f = g f' := congrArg Subtype.val he
  have h1 := hgw f
  have h2 := hgw f'
  rw [he] at h1
  exact Subtype.ext (by omega)

end
end NSShort
