import Dec30NXSolidPrime

/-! One simultaneous congruence model suffices at each requested modulus. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

def line (x : ℤ) : Eis := ⟨x,1-x⟩

def Seed (n m : ℤ) : Prop := ∃ x z : ℤ, ∃ A C R : Eis,
  Bound m 2 z ∧ Bound m 1 (line x).norm ∧
  z^3+(line x).norm ≡ n [ZMOD m] ∧
  EqE m (27*line x) (norm3 (n:Eis) A C R)

variable {m n t B : ℤ} {X T : Eis}

theorem clear (i : EqE (27*m) (27*X) T) :
    ∃ Y : Eis, EqE m X Y ∧ T=27*Y := by
  obtain ⟨r,e⟩ := i.re.dvd
  obtain ⟨s,j⟩ := i.im.dvd
  have e27 : (27:Eis)=⟨27,0⟩ := by decide +kernel
  rw [e27] at e j ⊢
  simp at e j
  refine ⟨⟨X.re+m*r,X.im+m*s⟩,⟨Int.modEq_iff_dvd.mpr ⟨r,by simp⟩,
    Int.modEq_iff_dvd.mpr ⟨s,by simp⟩⟩,?_⟩
  ext <;> simp
  · linear_combination e
  linear_combination j

theorem apply_seed (s : Seed n (B^30)) (hb : B≠0) (hb3 : 3∣B) (hn : n∣B) (ht : t∣B) :
    Reach n 1 t := by
  obtain ⟨x,z,A,C,R,e,f,u,j⟩ := s
  obtain ⟨T,l,k⟩ := first (pow_ne_zero 30 hb) n A C R
  have d : 27*B^25∣B^30 := by
    rw [show B^30=B^5*B^25 by ring]
    exact mul_dvd_mul ((pow_dvd_pow_of_dvd hb3 3).trans (pow_dvd_pow _ (by decide : 3≤5))) (dvd_refl _)
  obtain ⟨Y,v,w⟩ := clear ((j.trans l).of_dvd d)
  have h : B∣B^25 := dvd_pow_self _ (by decide)
  have j25 : B^25∣B^30 := pow_dvd_pow _ (by decide)
  refine patch (Y:=Y) (K:=Y.norm) (S:=z) hb hb3 hn ht (by simp) ?_ ?_ ?_ ?_ ?_
  · have p := (v.of_dvd (ht.trans h)).mark'
    simpa [line,mark] using p
  · exact fun p hp i => e _ hp (i.trans (h.trans j25))
  · intro p hp i b
    have v2 := v.norm.of_dvd ((pow_dvd_pow_of_dvd i (1+1)).trans
      (pow_dvd_pow _ (by decide : 1+1≤25)))
    exact f p hp (i.trans (h.trans j25)) (v2.dvd_iff.mpr b)
  · simpa using (u.of_dvd j25).sub v.norm
  intro p hp i b
  apply k p hp (fun h => i ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h))
  rw [w,map_mul]
  exact dvd_mul_of_dvd_right b _

#print axioms clear
#print axioms apply_seed

end Solid

end ThreeCubesResearch.NX
