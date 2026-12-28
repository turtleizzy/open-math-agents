import Dec28SpinForms

/-! Normalizing the scale to one modulo any modulus coprime to the index. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra
open ResidualTransfer (Rel)

variable {m n n' d k : ℤ} {L h u v L' h' u' v' : Eis}

theorem scale_norm (r : ℤ) (h : Eis) : ((r:Eis)*h).norm = r^2*h.norm := by
  rw [_root_.map_mul,norm_intCast,Int.cast_id]

theorem scale_cross (r : ℤ) (h v : Eis) :
    cross (r*h) (r*v)=r^2*cross h v := by
  simp [cross]
  ring

theorem System.scale (e : System n d L h u v) (r : ℤ) :
    System n (r*d) (r*L) (r*h) (r*u) (r*v) := by
  constructor
  · rw [Int.cast_mul]
    exact mul_dvd_mul_left _ e.integral
  · have hs : lowForm n (r*L) (r*h) (r*u) (r*v) = r^2*lowForm n L h u v := by
      simp [lowForm,polar,scale_norm]; ring
    rw [hs,e.low,mul_zero]
  · have hs : highForm n (r*L) (r*h) (r*u) (r*v) = r^2*highForm n L h u v := by
      simp [highForm,polar,scale_norm]; ring
    rw [hs,e.high]
    ring
  · have hs : detForm n (r*L) (r*h) (r*u) (r*v) = (r:Eis)^3*detForm n L h u v := by
      unfold detForm; ring
    rw [hs,e.det,Int.cast_mul,mul_pow]

def Supplied (n m k : ℤ) : Prop :=
  ∃ L h u v : Eis, Near n m k L h u v ∧ IsCoprime m h.norm

theorem supply (e : System n d L h u v) (hn : n ≡ n' [ZMOD m])
    (hd : IsCoprime m d) (hc : IsCoprime m h.norm) (hk : cross h v ≡ d^2*k [ZMOD m]) :
    Supplied n' m k := by
  obtain ⟨i,r,hi⟩ := hd
  have hr : IsCoprime m r := ⟨i,d,by linear_combination hi⟩
  have er : r*d ≡ 1 [ZMOD m] :=
    Int.modEq_iff_dvd.mpr ⟨i,by linear_combination -hi⟩
  have es := e.scale r
  refine ⟨r*L,r*h,r*u,r*v,⟨?_,?_,?_,?_⟩,?_⟩
  · refine (low_congr hn.symm (Rel.refl _) (Rel.refl _) (Rel.refl _) (Rel.refl _)).trans ?_
    rw [es.low]
  · refine (high_congr hn.symm (Rel.refl _) (Rel.refl _) (Rel.refl _) (Rel.refl _)).trans ?_
    rw [es.high]
    simpa using (er.pow 2).mul_left (-2)
  · refine (det_congr hn.symm (Rel.refl _) (Rel.refl _) (Rel.refl _) (Rel.refl _)).trans ?_
    rw [es.det]
    simpa using (Rel.cast er).pow 3
  · rw [scale_cross]
    refine (hk.mul_left (r^2)).trans ?_
    rw [← mul_assoc,← mul_pow]
    simpa using (er.pow 2).mul_right k
  · rw [scale_norm]
    exact (hr.pow_right).mul_right hc

end ThreeCubesResearch.Spin
