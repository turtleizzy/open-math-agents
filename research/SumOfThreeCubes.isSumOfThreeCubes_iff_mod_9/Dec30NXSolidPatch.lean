import Dec30NXSolidCover

/-! An exact integral approximation from a first norm with controlled prime support. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {B n h K S t : ℤ} {Y : Eis}

def Reach (n h t : ℤ) : Prop :=
  ∀ H : ℤ, ∃ X : Eis, ∃ z : ℤ, h ≡ mark X [ZMOD t] ∧ z^3+h*X.norm=n ∧ H < |z|

theorem patch (hb : B≠0) (hb3 : 3∣B) (hbN : n∣B) (ht : t∣B)
    (k : K=h*Y.norm) (f : h ≡ mark Y [ZMOD t])
    (sz : Bound B 2 S) (sk : Bound B 1 K)
    (q : S^3 ≡ n-K [ZMOD B^25])
    (good : ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣B → (p:ℤ)∣K → At p n) : Reach n h t := by
  obtain ⟨z,u,c,d,g⟩ := sz.split
  rw [c] at q
  obtain ⟨b,v,a,r,w⟩ := sk.split
  rw [pow_one] at r
  have l : v≠0 := fun e => sk 3 Nat.prime_three hb3 (by rw [a,e];simp)
  have s : Supported v (n-K) := by
    intro p hp i
    have j := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp (restrict w i (dvd_refl _))
    have b' : (p:ℤ)∣K := by rw [a]; exact dvd_mul_of_dvd_right i _
    obtain ⟨x,e⟩ := good p hp j b'
    have ez := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr b'
    refine ⟨fun t => j (t.trans hb3),?_,x,by rw [Int.cast_sub,ez,sub_zero,e]⟩
    intro l
    exact j ((show (p:ℤ)∣n by simpa using dvd_add l b').trans hbN)
  obtain ⟨A,co,na,i,j⟩ := datum hb hb3 q g d w s l
  have x : 3*z*(b*t)∣B^10 := by
    have o := mul_dvd_mul (mul_dvd_mul hb3 d) (mul_dvd_mul r ht)
    rw [show B*B^2*(B*B)=B^5 by ring] at o
    exact o.trans (pow_dvd_pow _ (by decide : 5≤10))
  have y : 3*(z*A)*(K*t)∣B^10*v*A := by
    rw [a,show 3*(z*A)*(b*v*t)=3*z*(b*t)*v*A by ring]
    exact mul_dvd_mul (mul_dvd_mul x (dvd_refl _)) (dvd_refl _)
  have o : K*t ∣ B^10*v := by
    rw [a,mul_right_comm]
    exact mul_dvd_mul ((dvd_mul_left _ _).trans x) (dvd_refl _)
  intro H
  obtain ⟨X,Z,l1,l2,l3⟩ := supply k rfl co (mul_ne_zero (pow_ne_zero 10 hb) l)
    na (dvd_mul_left _ _) i j y o H
  exact ⟨X,Z,f.trans l1,l2,l3⟩

#print axioms patch

end Solid

end ThreeCubesResearch.NX
