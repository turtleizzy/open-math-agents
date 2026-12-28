import Dec28RelativeRatio

/-! Power-ratio control and coprime polynomial values along a common progression. -/
namespace ThreeCubesResearch.CubicBalance

open Polynomial

theorem dilate {s : ℕ} (hs : s≠0) (f : ℤ[X]) (fn : f.eval 0 ≠ 0)
    {h L H a : ℤ} (hn : h≠0) (pL : 0<L) (pH : 0<H) (pa : 0<a) :
    ∃ u v J : ℤ, 0<u ∧ 0<v ∧ J≠0 ∧ Near L (H*v^s) (a*u^s) ∧
      ∀ i : ℤ, J∣i → IsCoprime (1+h*(v*i)^s) (f.eval (u*i)) := by
  obtain ⟨p,big,hp⟩ := Nat.exists_infinite_primes ((h*f.eval 0).natAbs+1)
  have ne : ((h*f.eval 0:ℤ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro d
    have e : p∣(h*f.eval 0).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr d
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hn fn)) e
    omega
  rw [Int.cast_mul] at ne
  obtain ⟨u,v,pu,pv,zu,zv,fit⟩ := choose_ratio hs hp pL pH pa
  have hm : ((h*v^s:ℤ):ZMod p)≠0 := by
    simpa [zv] using (show (h:ZMod p)≠0 from left_ne_zero_of_mul ne)
  let F := f.comp (C u*X)
  let φ := Int.castRingHom (ZMod p)
  have fm : F.map φ=C (φ (f.eval 0)) := by
    have eu : φ u=0 := zu
    unfold F
    rw [map_comp,Polynomial.map_mul,map_C,eu,map_zero,zero_mul,comp_zero,
      ←eval_map_apply φ 0,map_zero]
  obtain ⟨J,nJ,w⟩ := resultant_factor F hs hp (c:=f.eval 0) fm
    (right_ne_zero_of_mul ne) hm
  exact ⟨u,v,J,pu,pv,nJ,fit,fun i d => by simpa [F,eval_comp,mul_pow,mul_assoc] using w i d⟩

#print axioms dilate

end ThreeCubesResearch.CubicBalance
