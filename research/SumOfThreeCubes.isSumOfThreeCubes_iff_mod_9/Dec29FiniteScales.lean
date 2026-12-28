import Dec29FiniteReach

/-! Two unusually short prefixes in a finite row suffice. -/
namespace ThreeCubesResearch.FiniteLift

def Checkpoint (B : ℤ) (i : ℕ) (T : ℕ → Tri) : Prop :=
  Box B (i*72) (T (i*128))

variable {a i j r s t L : ℕ} {T : ℕ → Tri} {B n x : ℤ}

theorem Small.base (h : Small B (i*j) x) (p : 1 ≤ i) : Small (B^i) j x := by
  have d := h.ten
  refine ⟨d.trans ?_,by rw [←pow_mul]; exact h.le⟩
  simpa using pow_le_pow_right₀ (show 1 ≤ B by omega) p

theorem Box.base {u : Tri} (h : Box B (i*j) u) (p : 1 ≤ i) : Box (B^i) j u :=
  ⟨h.x.base p,h.y.base p,h.z.base p⟩

namespace Row

theorem scene (e : Row B n a r L T) (ri : r ≤ i) (ip : 1 ≤ i) (li : i*512 ≤ L)
    (w : Checkpoint B i T) : Scene (B^i) n (T i) (T (i*128)) (T L) := by
  refine ⟨(e.target.mono (by omega : 1 ≤ i*1)).base ip,
    ((e.size i ri (by omega)).mono (by omega : i ≤ i*1)).base ip,Box.base w ip,?_,?_⟩
  · rw [←pow_mul]
    exact e.near _ _ (by omega) (by omega) le_rfl
  · rw [←pow_mul]
    apply Int.modEq_iff_dvd.mpr
    have h := e.fits L 0 (by omega) le_rfl (by simp)
    rw [←neg_sub (F (T L)) n]
    exact dvd_neg.mpr ((pow_dvd_pow B (by omega : i*512 ≤ L+0)).trans h)

theorem recover (nc : Noncube n) (e : Row B n a r L T)
    (r0 : 12*a ≤ r) (s0 : r*512*a ≤ s) (t0 : s*512*a ≤ t) (lt : t*3+4 ≤ L)
    (w : Checkpoint B r T) (w' : Checkpoint B s T) :
    F (T (r*128))=n ∨ F (T (s*128))=n ∨ F (T t)=n := by
  have pos := e.pos
  have hr := (Nat.le_mul_of_pos_right (r*512) pos).trans s0
  have hs := (Nat.le_mul_of_pos_right (s*512) pos).trans t0
  have pr : 12 ≤ r := by omega
  have ps : 12 ≤ s := by omega
  by_cases v0 : ∀ v, Short B (B^(s*512)) (T L) v → v=O
  · have z := e.stationary (by omega : r ≤ t) (by omega : t ≤ L) le_rfl t0 v0
    have h := e.fits L 0 (by omega) le_rfl (by simp)
    rw [z] at h
    have b := e.size t (by omega) (by omega)
    exact Or.inr (Or.inr (sub_eq_zero.mp ((b.cubic.sub e.target).vanish (by omega) h)))
  push Not at v0
  obtain ⟨v,hv,nv⟩ := v0
  have w0 := e.reach le_rfl (by omega : r ≤ r*128) (by omega) r0
  have p0 := e.reach le_rfl (by omega : r ≤ L) le_rfl r0
  have w1 := e.reach (by omega : r ≤ s) (by omega : s ≤ s*128) (by omega) s0
  have p1 := e.reach (by omega : r ≤ s) (by omega : s ≤ L) le_rfl s0
  have tl : t ≤ L := by omega
  have sl : s ≤ L := by omega
  have rs : r ≤ s := by omega
  have scene1 := e.scene le_rfl (by omega) (hr.trans sl) w
  have scene2 := e.scene rs (by omega) (hs.trans tl) w'
  have d0 := pow_dvd_pow B (by omega : 12 ≤ r*512)
  have d1 := pow_dvd_pow B (Nat.mul_le_mul_right 512 rs)
  rw [pow_mul B r 512] at d0 d1 w1 p1
  rw [pow_mul B s 512] at d1 hv
  have d := e.target.ten
  have b : 1 ≤ B := by omega
  have g := either_point nc e.target
    (pow_le_pow_right₀ b (by omega : 5 ≤ r))
    (pow_le_pow_right₀ b (by omega : 2 ≤ s))
    d0 d1 scene1 scene2 w0 p0 w1 p1 hv nv
  exact g.imp_right Or.inl

end Row

#print axioms Row.recover

end ThreeCubesResearch.FiniteLift
