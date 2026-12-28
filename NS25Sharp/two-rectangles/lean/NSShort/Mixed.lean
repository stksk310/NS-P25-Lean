import NSShort.TopSlice

/-!
# A mixed divisor cannot shorten the translated rectangle

The same argument works for a positive pivot and a three-cycle.
An oriented wrap supplies a representative opposite the critical power of w.
In the pure case the paired pure power of z plays this role instead.
-/

noncomputable section
namespace NSShort.Tie
open NS25Lean NS25Lean.L2C NS25Lean.ChosenBase
variable {Gamma : NumericalSemigroup} {B : Data Gamma} {F : Frame}
  {a b c m : ℕ} (T : Tie B F a b c)
include T

/-- Below the right edge of the unique wrap a mixed minimal generator
in y,z must face a monomial containing both w and x. -/
theorem mixed_opposite (hcase : 0 < c ∨ Pair B F.w F.z)
    (hW : (Wrap B F a).Subsingleton) (hp : (0,b+m,c) ∈ Wrap B F a) (hm : 0 < m)
    {i j : ℕ} (hg : (0,i,j) ∈ MinGen (J B F)) (hi : 0 < i) (hj : 0 < j)
    (hi' : i < b+m) :
    ∃ q, weight B q = weight B (F.tri (0,i,j)) ∧ 0 < q F.w ∧ 0 < q F.x := by
  have away : ∀ s, Conn B (F.tri (0,i,j)) s → s F.w = 0 := by
    intro s hs
    by_contra hn
    have he := hW ⟨hg,T.ha,s,hs,by omega⟩ hp
    simp at he
    omega
  obtain ⟨q,hq,hqw⟩ := (J_iff_tri _).mp hg.1
  by_contra hn
  push Not at hn
  obtain ⟨hs,hw⟩ := sing_of_pure (F := F) hq hqw (by simp) (fun s he hsw => by
    refine eq_single_w (by have := hn s he hsw; omega) ?_ ?_
    · by_contra h
      have := away s (Conn.of_shared he.symm F.y (by simpa) (by omega))
      omega
    · by_contra h
      have := away s (Conn.of_shared he.symm F.z (by simpa) (by omega))
      omega)
  rcases hcase with hc | ⟨_,σ,k,hs',hk,hsk⟩
  · obtain ⟨r,u,v,σ,he,hr,hra,_,_,hs',hsr⟩ := T.wrap_sing hp hc
    simp only [Prod.mk.injEq] at he
    rw [hs.unique hs', ← hsr] at hw
    have hc' := Conn.of_shared hw F.y (by simpa) (by simp; omega)
    have h := rel_eq (p := (0,i,j)) (p' := (r,u,v)) T.ha hra (T.nf.rel_of_conn hc' away)
    simp at h
    omega
  · rw [hs.unique hs', hsk] at hw
    have he : weight B (F.tri (0,i,j)) = weight B (F.tri (0,0,k)) := by
      rw [hw,weight_tri]; simp
    have hc' := Conn.of_shared he F.z (by simpa) (by simpa using hk.1)
    have h := rel_eq (p := (0,i,j)) (p' := (0,0,k)) T.ha T.ha (T.nf.rel_of_conn hc' away)
    simp at h
    omega

/-- Cancel against the opposite x,w monomial. No upper bound on its
x-exponent is needed. -/
theorem mixed_cancel (hcase : 0 < c ∨ Pair B F.w F.z)
    (hW : (Wrap B F a).Subsingleton) (hp : (0,b+m,c) ∈ Wrap B F a) (hm : 0 < m)
    {i j : ℕ} (hg : (0,i,j) ∈ MinGen (J B F)) (hi : 0 < i) (hi' : i < b+m) :
    c < j ∧ J B F (a-1) 0 (j-c) := by
  have hj : c < j := by
    by_contra h
    have he := hp.1.2 0 i j le_rfl hi'.le (by simpa using not_lt.mp h) hg.1
    simp at he
    omega
  obtain ⟨q,hq,hw,hx⟩ := T.mixed_opposite hcase hW hp hm hg hi (by omega) hi'
  have he := T.heq
  have hi'' : i < b := by
    by_contra h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_lt hj
    have heq : weight B (F.tri (0,b+r,c+s+1)) = weight B (F.tri (a,r,s+1)) := by
      simp only [weight_tri]; linarith
    have ha := T.ha
    have hconn := (Conn.of_shared heq F.z (by simp) (by simp)).trans
      (Conn.of_shared (heq.symm.trans hq.symm) F.x (by simpa) hx)
    have hbad := hW ⟨hg,ha,q,hconn,hw⟩ hp
    simp at hbad
    omega
  have eq := F.weight_eq B q
  rw [hq,weight_tri] at eq
  simp only at eq
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_lt hx
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_lt hi''
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' T.ha
  rw [hr] at eq
  refine ⟨by omega, ?_⟩
  rw [show c+t+1-c = t+1 by omega, Nat.add_sub_cancel]
  exact J_mk (q F.w) r (q F.y+s+1) (q F.z) hw (by linarith)

end NSShort.Tie
