import Dec30QCReturnPower

/-! Coprimality of the tangent coordinates makes the scaled ratio integral, retaining the quartic degree in the height estimate. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

theorem primitive_powers (e : dot U v=1) (k : ℕ) :
    ∃ W, dot W (fun i => v i^k)=1 := by
  have nz : (fun i => v i^k) ≠ (0:Vec) := by
    obtain ⟨i,y⟩ := exists_coord (MeshContact.dot_ne e)
    exact fun h => pow_ne_zero k y (congrFun h i)
  obtain ⟨d,N,W,pd,f,g⟩ := MeshSharp.primitive nz
  have h : d=1 := by
    by_contra ne
    obtain ⟨q,hq,x⟩ := Nat.exists_prime_and_dvd (show d.natAbs ≠ 1 by omega)
    have z (i : Fin 3) : (q:ℤ) ∣ v i := by
      apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow (n:=k)
      exact (Int.natCast_dvd.mpr x).trans ⟨N i,congrFun f i⟩
    have b := Seven.dot_dvd U z
    rw [e] at b
    have r : q ∣ 1 := by exact_mod_cast b
    exact hq.ne_one (Nat.eq_one_of_dvd_one r)
  exact ⟨W,by rw [f,h,one_smul,g]⟩

theorem Cone.primitive (h : Cone α A v) (e : dot U v=1) : α.m ∣ α.l*Return.common A := by
  obtain ⟨W,z⟩ := primitive_powers e 36
  have m : α.m ∣ dot W ((α.l*Return.common A) • (fun i => v i^36 : Vec)) := by
    apply Seven.dot_dvd
    intro i
    rw [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact (h.common i).dvd
  rwa [MeshContact.dot_scale,z,mul_one] at m

theorem Cone.height (h : Cone α A v) (e : dot U v=1) (c : Return.common A ≠ 0)
    (l : α.l ≠ 0) (w : α.V=sz v) : α.V^4 ≤ α.B*α.L^472 := by
  obtain ⟨q,z⟩ := h.primitive e
  have n : α.m*q ≠ 0 := z ▸ mul_ne_zero l c
  have mq := left_ne_zero_of_mul n
  have pq : 1 ≤ |q| := by have := abs_pos.mpr (right_ne_zero_of_mul n);omega
  obtain ⟨i,a⟩ := max_coord v
  have y := (h.common i).estimate mq (show α.l*(Return.common A*v i^36)=α.m*(q*v i^36) by
    rw [← mul_assoc,z,mul_assoc])
  rw [abs_mul,abs_pow,a,← w] at y
  apply le_of_mul_le_mul_right _ (pow_pos α.pv' 32)
  rw [mul_assoc α.B,← pow_add]
  exact (le_mul_of_one_le_left (pow_nonneg α.pv'.le _) pq).trans y

#print axioms primitive_powers
#print axioms Cone.height

end
end Return

end ThreeCubesResearch.QC
