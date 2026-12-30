import Dec30NXSyncCover

/-! An arbitrarily large exact solution preserving one local cube root and a unit norm multiplier. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {B n K S t : ℤ}

def Extend (n K t S : ℤ) : Prop :=
  ∀ H : ℤ, ∃ X : Eis, ∃ z : ℤ, EqE t 1 X ∧ S ≡ z [ZMOD t] ∧ z^3+K*X.norm=n ∧ H < |z|

theorem patch₂ (hb : B≠0) (hb3 : 3∣B) (hbN : n∣B) (ht : t∣B)
    (sz : ∃ z u : ℤ, S=z*u ∧ z∣B^2 ∧ IsCoprime u B) (sk : ∃ b v, K=b*v ∧ b∣B^6 ∧ IsCoprime v B ∧ v≠0)
    (q : S^3 ≡ n-K [ZMOD B^25])
    (good : ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣B → (p:ℤ)∣K → At p n) : Extend n K t S := by
  obtain ⟨z,u,c,d,g⟩ := sz
  rw [c] at q
  obtain ⟨b,v,a,r,w,l⟩ := sk
  have s : Supported v (n-K) := by
    intro p hp i
    have j := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp (restrict w i (dvd_refl _))
    have b' : (p:ℤ)∣K := by rw [a]; exact dvd_mul_of_dvd_right i _
    obtain ⟨x,e⟩ := good p hp j b'
    have ez := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr b'
    refine ⟨fun t => j (t.trans hb3),?_,x,by rw [Int.cast_sub,ez,sub_zero,e]⟩
    intro l
    exact j ((show (p:ℤ)∣n by simpa using dvd_add l b').trans hbN)
  obtain ⟨A,co,na,i,j,z0⟩ := datum' hb hb3 q g d w s l
  have x : 3*z*(b*t)∣B^10 := by
    have o := mul_dvd_mul (mul_dvd_mul hb3 d) (mul_dvd_mul r ht)
    rw [show B*B^2*(B^6*B)=B^10 by ring] at o
    exact o
  have y : 3*(z*A)*(K*t)∣B^10*v*A := by
    rw [a,show 3*(z*A)*(b*v*t)=3*z*(b*t)*v*A by ring]
    exact mul_dvd_mul (mul_dvd_mul x (dvd_refl _)) (dvd_refl _)
  have o : K*t ∣ B^10*v := by
    rw [a,mul_right_comm]
    exact mul_dvd_mul ((dvd_mul_left _ _).trans x) (dvd_refl _)
  intro H
  obtain ⟨X,Z,l1,l2,l3,l4⟩ := supply' rfl co (mul_ne_zero (pow_ne_zero 10 hb) l)
    na (dvd_mul_left _ _) i j y o H
  exact ⟨X,Z,l1,by rw [c]; exact (z0.of_dvd (dvd_pow ht (by decide))).trans l2,l3,l4⟩

#print axioms patch₂

theorem patch' (hb : B≠0) (hb3 : 3∣B) (hbN : n∣B) (ht : t∣B)
    (sz : Bound B 2 S) (sk : ∃ b v, K=b*v ∧ b∣B^6 ∧ IsCoprime v B ∧ v≠0)
    (q : S^3 ≡ n-K [ZMOD B^25])
    (good : ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣B → (p:ℤ)∣K → At p n) : Extend n K t S :=
  patch₂ hb hb3 hbN ht sz.split sk q good

#print axioms patch'

end Sync

end ThreeCubesResearch.NX
