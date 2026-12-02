import FlexAvoidance
import Mathlib.Algebra.Polynomial.Homogenize

/-! A single resultant bounds all common divisors of two binary cubics at
primitive integer pairs, including prime powers and points in both charts. -/

namespace ThreeCubesResearch.ProjectiveResultant

open Polynomial

noncomputable def value (f : ℤ[X]) (u v : ℤ) :=
  MvPolynomial.eval ![u,v] (f.homogenize 3)

private theorem bezout (f g T : ℤ[X]) (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 3)
    (hT : T.degree < 6) : ∃ A B : ℤ[X], A.natDegree ≤ 2 ∧ B.natDegree ≤ 2 ∧
      f*A+g*B=C (resultant f g 3 3)*T := by
  let T' : degreeLT ℤ (3+3) := ⟨T,by simpa [mem_degreeLT] using hT⟩
  let Z := adjSylvester (m:=3) (n:=3) f g T'
  have h : (sylvesterMap f g hf hg Z).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester f g hf hg) T').1)
  have deg (a : degreeLT ℤ 3) : (a.1 : ℤ[X]).natDegree ≤ 2 := by
    have e : (a.1 : ℤ[X]).degree < 3 := (mem_degreeLT.mp a.2)
    by_cases h : (a.1 : ℤ[X]) = 0
    · simp [h]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).2 e)
  exact ⟨Z.2,Z.1,deg Z.2,deg Z.1,by simpa [Algebra.smul_def,Z,T',sylvesterMap,add_comm] using h⟩

/-- Every common divisor divides the same integer for all primitive inputs. -/
theorem bound (f g : ℤ[X]) (hf : f.natDegree = 3) (hg : g.natDegree ≤ 3)
    (hc : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    (k u v : ℤ) (huv : IsCoprime u v) (h1 : k ∣ value f u v) (h2 : k ∣ value g u v) :
    resultant f g 3 3 ≠ 0 ∧ k ∣ resultant f g 3 3 := by
  let R := resultant f g 3 3
  have hn : resultant f g ≠ 0 := by
    have h := resultant_ne_zero _ _ hc
    change resultant _ _ (f.map _).natDegree (g.map _).natDegree ≠ 0 at h
    rw [natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_map_eq_of_injective Int.cast_injective,resultant_map_map] at h
    exact fun e => h (by rw [e,map_zero])
  have hR : R ≠ 0 := by
    have h := resultant_add_right_deg f g 3 g.natDegree (3-g.natDegree) le_rfl
    rw [Nat.add_sub_of_le hg,← hf,← leadingCoeff] at h
    dsimp [R]
    rw [← hf,h]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr
      (fun e => by simp [e] at hf))) hn
  refine ⟨hR,?_⟩
  let ev := MvPolynomial.eval ![u,v]
  have dvd (T : ℤ[X]) (hT : T.degree < 6) : k ∣ ev ((C R*T).homogenize 5) := by
    obtain ⟨A,B,hA,hB,he⟩ := bezout f g T hf.le hg hT
    change f*A+g*B=C R*T at he
    rw [← he,homogenize_add,show 5=3+2 by decide,homogenize_mul _ _ hf.le hA,
      homogenize_mul _ _ hg hB,map_add,map_mul,map_mul]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have hx : k ∣ R*u^5 := by
    have hd := dvd (X^5) (by simp; decide)
    rw [homogenize_C_mul,homogenize_X_pow (le_refl 5)] at hd
    simpa [ev] using hd
  have hy : k ∣ R*v^5 := by
    have hd := dvd 1 (by simp)
    rw [mul_one,homogenize_C] at hd
    simpa [ev] using hd
  obtain ⟨x,y,e⟩ := huv.pow_left (m:=5) |>.pow_right (n:=5)
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨x*a+y*b,by linear_combination x*ha+y*hb-R*e⟩

end ThreeCubesResearch.ProjectiveResultant
