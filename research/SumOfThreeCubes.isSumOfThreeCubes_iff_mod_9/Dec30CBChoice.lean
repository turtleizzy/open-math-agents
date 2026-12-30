import Dec30CBPrivate

/-! A negative slope with a visible prime of exponent one and a variable third coordinate. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Family

theorem pick {M : ℤ} (pos : 0<M) (bad : Finset ℚ) (h : ℤ) :
    ∃ t : ℤ, h<t ∧ 2≤t ∧ 18*M ∣ t ∧
    ∀ r z : ℤ, r≠0 → Free bad (((-t)^3-1)*r^3) (z^3) := by
  let m := 18*M
  have mp : 0 < m := by unfold m;omega
  obtain ⟨p,hp,lp,bp,ok⟩ := private_prime bad m.natAbs
  let : Fact p.Prime := ⟨hp⟩
  have cp : IsCoprime m (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (hp.coprime_iff_not_dvd.mpr (fun d => lp.not_ge (Nat.le_of_dvd (by omega) d))).symm
  obtain ⟨i,j,e⟩ := cp.pow_right (n:=2)
  let a := -i*m*(1+p)
  let v := |a|+|h|+2
  let t := a+v*(m*(p:ℤ)^2)
  have top : v≤v*(m*(p:ℤ)^2) :=
    le_mul_of_one_le_right (by unfold v;positivity)
      (by have : 0 < m*(p:ℤ)^2 := by positivity
          omega)
  have low : |h|+2≤t := by
    unfold t
    have u : |a|+|h|+2=v := rfl
    linarith only [u,top,neg_le_abs a]
  have t2 : 2≤t := by linarith only [low,abs_nonneg h]
  have q : (p:ℤ)^2 ∣ -t-1-p := by
    refine ⟨-j*(1+p)-v*m,?_⟩
    unfold t a
    linear_combination (1+(p:ℤ))*e
  have nt : (-t)^3-1≠0 := by
    have inc : StrictMono (fun i : ℤ => i^3) := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
    have u : (-t)^3<0^3 := inc (by omega)
    omega
  refine ⟨t,by linarith only [low,le_abs_self h],t2,?_,?_⟩
  · exact ⟨-i*(1+p)+v*(p:ℤ)^2,by unfold t a m;ring⟩
  intro r z rn
  exact free ok (pair_val bp rfl q) nt rn

theorem coprime {t b r z : ℤ} (i : 18 ∣ t) (e : b=(-t)^3-1)
    (r0 : r=radius b) (z0 : z=t-1) :
    IsCoprime z ((-t)*r) ∧ IsCoprime z b := by
  obtain ⟨j,tj⟩ := i
  have zt : IsCoprime z (-t) := ⟨-1,-1,by linear_combination -z0⟩
  have zr : IsCoprime z r := by
    refine ⟨-1-6*j*(2+2*t+2*t^2+t^3+t^4+t^5),2*j,?_⟩
    rw [z0,r0,e,tj]
    unfold radius
    ring
  have zb : IsCoprime z b := by
    refine ⟨-1-9*j*(t^2+t+1),-9*j,?_⟩
    rw [z0,e,tj]
    ring
  exact ⟨zt.mul_right zr,zb⟩

#print axioms pick
#print axioms coprime
end Family

end ThreeCubesResearch.Bridge
