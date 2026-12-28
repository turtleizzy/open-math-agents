import Dec27CRTaxGrowth

/-! Perturbing the limiting direction by the two Pell coordinates
preserves the strict linear inequalities at sufficiently large scales. -/
namespace ThreeCubesResearch.CubicReturn.Taxicab

def size (V : Row) : ℤ := |V.x|+|V.y|+|V.z|+|V.t|

theorem size_nonneg (V : Row) : 0 ≤ size V := by
  unfold size
  positivity

theorem shape {W T : Row} {H k E : ℤ} (old : Short 0 W)
    (hx : |T.x| ≤ E) (hy : |T.y| ≤ E) (hz : |T.z| ≤ E) (ht : |T.t| ≤ E)
    (kp : 200*E<k) (hk : 200 * |H|<k) : Short H (comb k 1 W T) := by
  rcases old with ⟨_,h₀,h₁,h₂,h₃,h₄⟩
  have pos : 0 ≤ k := by have := abs_nonneg H; omega
  have g₀ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ -W.t) pos
  have g₁ := mul_le_mul_of_nonneg_left (by omega : 1-W.t ≤ 160*(-W.z)) pos
  have g₂ := mul_le_mul_of_nonneg_left (by omega : 1-W.z ≤ W.x) pos
  have g₃ := mul_le_mul_of_nonneg_left (by omega : 1+W.x ≤ W.y) pos
  have g₄ := mul_le_mul_of_nonneg_left (by omega : 1+12*W.y ≤ 11*(-W.t)) pos
  rw [abs_le] at hx hy hz ht
  simp only [Short,comb,one_mul]
  have ep : 0 ≤ E := by omega
  obtain ⟨xa,xb⟩ := hx
  obtain ⟨ya,yb⟩ := hy
  obtain ⟨za,zb⟩ := hz
  obtain ⟨ta,tb⟩ := ht
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [ep,kp,hk,g₀,g₁,g₂,g₃,g₄,xa,xb,ya,yb,za,zb,ta,tb,le_abs_self H]

namespace Seed

def scale (q : Seed) : ℤ := (q.D+1)*size q.V+size q.U

def bound (q : Seed) (n H : ℤ) := q.cutoff n (max (200*q.scale) (200 * |H|))

variable {q : Seed} {r s k n H : ℤ}

theorem OK.short (g : q.OK) (rp : 0<r) (sp : 0<s) (h : r^2-q.D*s^2=1)
    (level : G (comb r s q.V q.U)+3*q.B*k=n)
    (big : q.bound n H < s) : Short H (q.row r s k) := by
  have gt := growth g rp sp h level (show q.cutoff n (max (200*q.scale) (200 * |H|))<s from big)
  have kp : 200*(q.scale*s)<k := by
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left ..) sp.le).trans_lt gt
  have hk : 200 * |H|<k := (le_mul_of_one_le_right (by positivity) (by omega : 1 ≤ s)).trans_lt
    ((mul_le_mul_of_nonneg_right (le_max_right ..) sp.le).trans_lt gt)
  have e (v u : ℤ) (hv : |v| ≤ size q.V) (hu : |u| ≤ size q.U) :
      |r*v+s*u| ≤ q.scale*s := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos rp,abs_of_pos sp]
    calc
      _ ≤ (q.D+1)*s*size q.V+s*size q.U :=
        add_le_add (mul_le_mul (linear_bound g.pos sp h) hv (abs_nonneg _)
          (rp.le.trans (linear_bound g.pos sp h))) (mul_le_mul_of_nonneg_left hu sp.le)
      _ = _ := by unfold scale;ring
  have bounds (R : Row) :
      |R.x| ≤ size R ∧ |R.y| ≤ size R ∧ |R.z| ≤ size R ∧ |R.t| ≤ size R := by
    unfold size
    have := abs_nonneg R.x
    have hy := abs_nonneg R.y
    have hz := abs_nonneg R.z
    have ht := abs_nonneg R.t
    omega
  obtain ⟨vx,vy,vz,vt⟩ := bounds q.V
  obtain ⟨ux,uy,uz,ut⟩ := bounds q.U
  exact shape g.start (e _ _ vx ux) (e _ _ vy uy) (e _ _ vz uz) (e _ _ vt ut) kp hk

#print axioms OK.short
end Seed
end ThreeCubesResearch.CubicReturn.Taxicab
