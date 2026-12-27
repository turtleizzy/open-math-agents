import SquarefreeDenominatorProgressions
import Dec27TriCriterion

/-! A nonconstant cubic pencil on a noncube level varies in every coordinate. -/
namespace ThreeCubesResearch.ThreeFactors.Pencil
open Polynomial CubicPath PrimeDenominatorForms TangentPencil CubicCancellation

theorem pair {D F G : ℚ[X]} (hi : Irreducible D) (hd : D.natDegree=3)
    (hf : F.natDegree≤3) (hg : G.natDegree≤3)
    (hv : D^3 ∣ F^3+G^3) (hz : F^3+G^3≠0) : D ∣ F ∧ D ∣ G := by
  let Q := F^2-F*G+G^2
  have eq : (F+G)*Q=F^3+G^3 := by unfold Q; ring
  rw [←eq] at hv hz
  have h9 : (D^3).natDegree=9 := by rw [natDegree_pow,hd]
  have hL : D ∣ F+G := by
    by_contra n
    have le := natDegree_le_of_dvd ((hi.coprime_iff_not_dvd.mpr n).pow_left.dvd_of_dvd_mul_left hv)
      (right_ne_zero_of_mul hz)
    have hq : Q.natDegree ≤ 6 := by
      refine (natDegree_add_le ..).trans (max_le
        ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_pow]; omega
      · exact (natDegree_mul_le ..).trans (by omega)
      · rw [natDegree_pow]; omega
    omega
  have hQ : D ∣ Q := by
    by_contra n
    have le := natDegree_le_of_dvd ((hi.coprime_iff_not_dvd.mpr n).pow_left.dvd_of_dvd_mul_right hv)
      (left_ne_zero_of_mul hz)
    have := (natDegree_add_le F G).trans (max_le hf hg)
    omega
  have e : D ∣ F^2 := by
    have c := dvd_sub hQ (dvd_mul_of_dvd_left hL (G-2*F))
    have d := dvd_mul_of_dvd_right c (C (1/3:ℚ))
    rw [show Q-(F+G)*(G-2*F)=C (3:ℚ)*F^2 by unfold Q; rw [map_ofNat]; ring,
      ←mul_assoc,←map_mul,show (1/3:ℚ)*3=1 by norm_num,map_one,one_mul] at d
    exact d
  have a := hi.prime.dvd_of_dvd_pow e
  exact ⟨a,(dvd_add_right a).mp hL⟩

theorem quotient {D F : ℚ[X]} (hi : Irreducible D) (hd : D.natDegree=3)
    (hf : F.natDegree≤3) (he : D ∣ F) : ∃ r : ℚ, F=C r*D := by
  obtain ⟨g,rfl⟩ := he
  by_cases hz : g=0
  · exact ⟨0,by simp [hz]⟩
  rw [natDegree_mul hi.ne_zero hz,hd] at hf
  obtain ⟨r,e⟩ := natDegree_eq_zero.mp (show g.natDegree=0 by omega)
  exact ⟨r,by rw [e,mul_comm]⟩

theorem propagate {n : ℤ} (hn : ReciprocalPlane.Noncube n)
    {D U F G : ℚ[X]} (hi : Irreducible D) (hd : D.natDegree=3)
    (hu : U.natDegree≤3) (hf : F.natDegree≤3) (hg : G.natDegree≤3)
    (e : U^3+F^3+G^3=C (n:ℚ)*D^3) (dv : D ∣ U) : D ∣ F ∧ D ∣ G := by
  obtain ⟨r,hr⟩ := quotient hi hd hu dv
  have nz : (n:ℚ)-r^3 ≠ 0 := by
    intro z
    obtain ⟨a,ha⟩ := Dec26GU.rat_root (s:=0) (b:=n) (x:=r)
      (by simpa using (sub_eq_zero.mp z).symm)
    rw [←ha] at z
    exact hn a (by exact_mod_cast sub_eq_zero.mp z)
  have eq : F^3+G^3=C ((n:ℚ)-r^3)*D^3 := by
    rw [hr] at e
    rw [map_sub,map_pow]
    linear_combination e
  exact pair hi hd hf hg (by rw [eq]; exact dvd_mul_left ..)
    (by rw [eq]; exact mul_ne_zero (C_ne_zero.mpr nz) (pow_ne_zero 3 hi.ne_zero))

#print axioms propagate
end ThreeCubesResearch.ThreeFactors.Pencil
