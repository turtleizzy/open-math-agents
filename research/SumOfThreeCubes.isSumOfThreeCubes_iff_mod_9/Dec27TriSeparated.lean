import Dec27TriPencil

/-! From one varying numerator to three separated fractions. -/
namespace ThreeCubesResearch.ThreeFactors.Pencil
open Polynomial CubicPath PrimeDenominatorForms TangentPencil CubicCancellation

variable {n : ℤ} {A B E D : Point ℤ}

theorem all_or_none (hn : ReciprocalPlane.Noncube n)
    (q : Fin 4 → ℚ[X]) (hi : Irreducible (q 3)) (hd : (q 3).natDegree=3)
    (h : ∀ i, (q i).natDegree≤3) (e : On (C (n:ℚ)) q)
    (sep : ¬∀ i : Fin 3, q 3 ∣ q i.castSucc) (i : Fin 3) :
    IsCoprime (q 3) (q i.castSucc) := by
  apply hi.coprime_iff_not_dvd.mpr
  intro dv
  apply sep
  unfold On at e
  fin_cases i
  · obtain ⟨a,b⟩ := propagate hn hi hd (h 0) (h 1) (h 2) e dv
    intro j
    fin_cases j
    · exact dv
    · exact a
    · exact b
  · obtain ⟨a,b⟩ := propagate hn hi hd (h 1) (h 2) (h 0) (by linear_combination e) dv
    intro j
    fin_cases j
    · exact b
    · exact dv
    · exact a
  · obtain ⟨a,b⟩ := propagate hn hi hd (h 2) (h 0) (h 1) (by linear_combination e) dv
    intro j
    fin_cases j
    · exact a
    · exact b
    · exact dv

theorem integer_ratio {a b c d f g h k : ℤ} (cop : IsCoprime a d)
    {r : ℚ} (eq : polynomial f g h k=C r*polynomial a b c d) :
    ∃ t : ℤ, ∀ x y : ℤ, f*x^3+g*x^2*y+h*x*y^2+k*y^3 =
      (a*x^3+b*x^2*y+c*x*y^2+d*y^3)*t := by
  have e3 := congrArg (fun p : ℚ[X] => p.coeff 3) eq
  have e2 := congrArg (fun p : ℚ[X] => p.coeff 2) eq
  have e1 := congrArg (fun p : ℚ[X] => p.coeff 1) eq
  have e0 := congrArg (fun p : ℚ[X] => p.eval 0) eq
  simp only [polynomial,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at e3 e2 e1
  norm_num at e3 e2 e1
  simp [polynomial] at e0
  obtain ⟨u,v,e⟩ := cop
  have er : (u:ℚ)*a+v*d=1 := by exact_mod_cast e
  have ht : ((u*f+v*k:ℤ):ℚ)=r := by
    push_cast
    linear_combination (u:ℚ)*e3+(v:ℚ)*e0+r*er
  rw [←ht] at e3 e2 e1 e0
  refine ⟨u*f+v*k,fun x y => ?_⟩
  have ef : (f:ℤ)=(u*f+v*k)*a := by exact_mod_cast e3
  have eg : (g:ℤ)=(u*f+v*k)*b := by exact_mod_cast e2
  have eh : (h:ℤ)=(u*f+v*k)*c := by exact_mod_cast e1
  have ek : (k:ℤ)=(u*f+v*k)*d := by exact_mod_cast e0
  linear_combination x^3*ef+x^2*y*eg+x*y^2*eh+y^3*ek

theorem separated (hn : ReciprocalPlane.Noncube n)
    (ha : A 3≠0) (cop : IsCoprime (A 3) (D 3))
    (hi : Irreducible (polynomial (A 3) (B 3) (E 3) (D 3)))
    (hon : ∀ u v : ℤ, On n (atBinary A B E D u v))
    (i : Fin 3) {R : ℤ} (hR : R≠0)
    (bound : ∀ u v k : ℤ, IsCoprime u v → k∣atBinary A B E D u v 3 →
      k∣atBinary A B E D u v i.castSucc → k∣R) :
    ∀ j : Fin 3, IsCoprime (coordinates A B E D 3) (coordinates A B E D j.castSucc) := by
  let q := coordinates A B E D
  have hA : (A 3:ℚ)≠0 := by exact_mod_cast ha
  have hd : (q 3).natDegree=3 := by unfold q coordinates polynomial; compute_degree!
  have h (j : Fin 4) : (q j).natDegree≤3 := by unfold q coordinates polynomial; compute_degree
  have eq : On (C (n:ℚ)) q := by
    let z (j : Fin 4) := cubic (A j) (B j) (E j) (D j)
    have map (j) : (z j).map (Int.castRingHom ℚ)=q j := by
      simp [z,q,coordinates,cubic,polynomial]
    have e : z 0^3+z 1^3+z 2^3=C n*z 3^3 := Polynomial.funext (fun t => by
      simpa [z,cubic,On,atBinary] using hon t 1)
    simpa only [On,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,
      map_C,map,Int.coe_castRingHom] using congrArg (Polynomial.map (Int.castRingHom ℚ)) e
  apply all_or_none hn q hi hd h eq
  intro every
  obtain ⟨r,hr⟩ := quotient hi hd (h i.castSucc) (every i)
  obtain ⟨t,ht⟩ := integer_ratio cop hr
  obtain ⟨x,y,prim,large,_⟩ := SquarefreeCubicPositive.at_endpoint ha cop hi
    (show 0 < (1:ℕ) by decide) (by simpa using (isCoprime_one_left (x:=A 3))) R.natAbs
  let d := atBinary A B E D x y 3
  have hh : (R.natAbs:ℤ)<d := large
  have dv := bound x y d prim (dvd_refl _) ⟨t,ht x y⟩
  rw [Int.natCast_natAbs] at hh
  exact hh.not_ge (Int.le_of_dvd (abs_pos.mpr hR) (by rw [dvd_abs]; exact dv))

#print axioms separated
end ThreeCubesResearch.ThreeFactors.Pencil
