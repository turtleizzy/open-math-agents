import TangentLifts

/-! At a prime whose cube divides the target, a normalized tangent with
unit denominator and horizontal direction cannot specialize to the vertex
of the reduced cubic cone. At three the cubic congruence gains a digit. -/
namespace ThreeCubesResearch.TangentConeVertex
open CubicPath TangentPencil TangentLifts

private theorem binomial {d p x y : ℤ} (linear : d∣3*p) (cubic : d∣p^3)
    (same : p∣x-y) : d∣x^3-y^3 := by
  obtain ⟨k,hk⟩ := same
  rw [show x=y+p*k by linarith only [hk]]
  have id : (y+p*k)^3-y^3=(3*p)*(k*y*(y+p*k))+(p^3)*k^3 := by ring
  rw [id]
  exact dvd_add (dvd_mul_of_dvd_left linear _) (dvd_mul_of_dvd_left cubic _)

theorem endpoint {n : ℤ} {P U A : Point ℤ} {g : ℕ} (on : On n P)
    (prim : PrimitiveNumerators P) (hg : g=1 ∨ g=3) (hw : U 3=0)
    (norm : third n P U=scale (g:ℤ) A) (gc : IsCoprime (g:ℤ) (P 3))
    {p : ℕ} (hp : p.Prime) (target : (p:ℤ)^3∣n) (unit : ¬(p:ℤ)∣A 3) :
    ∃i : Fin 3, ¬(p:ℤ)∣A i.castSucc := by
  by_contra! allbad
  have gz : (g:ℤ)≠0 := by rw [Nat.cast_ne_zero];omega
  have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have dn : surface n U*P 3=(g:ℤ)*A 3 := by
    simpa [third,scale,hw] using congrFun norm 3
  obtain ⟨f,divf⟩ := gc.dvd_of_dvd_mul_right (dn ▸ dvd_mul_right (g:ℤ) (A 3))
  have ad : f*P 3=A 3 := by apply mul_left_cancel₀ gz;linear_combination dn-(P 3)*divf
  have fn : ¬(p:ℤ)∣f := fun d => unit (ad ▸ dvd_mul_of_dvd_left d _)
  have gthree : (g:ℤ)∣3 := by rcases hg with rfl|rfl <;> decide
  obtain ⟨h,hh⟩ := gthree
  let b := h*mix n U P
  have rel (i : Fin 4) : f*P i-b*U i=A i := by
    apply mul_left_cancel₀ gz
    have coord := congrFun norm i
    change surface n U*P i-3*mix n U P*U i=(g:ℤ)*A i at coord
    dsimp [b]
    linear_combination coord-(P i)*divf+(mix n U P*U i)*hh
  have bn : ¬(p:ℤ)∣b := by
    intro bzero
    obtain ⟨i,good⟩ := prim p hp
    have bd := dvd_add (allbad i) (dvd_mul_of_dvd_left bzero (U i.castSucc))
    rw [←rel i.castSucc,sub_add_cancel] at bd
    exact good ((pp.dvd_mul.mp bd).resolve_left fn)
  have sf : U 0^3+U 1^3+U 2^3=(g:ℤ)*f := by simpa [surface,hw] using divf
  have cube (d : ℤ) (lin : d∣3*(p:ℤ)) (cub : d∣(p:ℤ)^3) : d∣b^3*((g:ℤ)*f) := by
    have one (i : Fin 3) := binomial lin cub ((rel i.castSucc).symm ▸ allbad i)
    have sum := dvd_add (dvd_add (one 0) (one 1)) (one 2)
    change d∣((f*P 0)^3-(b*U 0)^3+((f*P 1)^3-(b*U 1)^3)+((f*P 2)^3-(b*U 2)^3)) at sum
    have id : (f*P 0)^3-(b*U 0)^3+((f*P 1)^3-(b*U 1)^3)+((f*P 2)^3-(b*U 2)^3) =
        n*(f*P 3)^3-b^3*((g:ℤ)*f) := by
      unfold On at on
      linear_combination f^3*on-b^3*sf
    rw [id] at sum
    exact (dvd_sub_right (dvd_mul_of_dvd_left (cub.trans target) _)).mp sum
  by_cases pg : (p:ℤ)∣(g:ℤ)
  · have eqp : p=3 := by
      have d : p∣3 := by exact_mod_cast pg.trans (show (g:ℤ)∣3 from ⟨h,hh⟩)
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d
    have eqg : g=3 := hg.resolve_left (by intro h;rw [h,Nat.cast_one] at pg;exact pp.not_isUnit (isUnit_of_dvd_one pg))
    have c := cube ((p:ℤ)^2) (by rw [eqp];decide) (pow_dvd_pow _ (by decide))
    have thick := (pp.coprime_iff_not_dvd.mpr bn).pow_left (m:=2) |>.pow_right (n:=3) |>.dvd_of_dvd_mul_left c
    rw [←eqp] at eqg
    rw [eqg,pow_two] at thick
    exact fn ((mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0)).mp thick)
  · have d := cube p (dvd_mul_left ..) (dvd_pow_self _ (by decide))
    exact fn ((pp.dvd_mul.mp ((pp.dvd_mul.mp d).resolve_left (fun z => bn (pp.dvd_of_dvd_pow z)))).resolve_left pg)

#print axioms endpoint
end ThreeCubesResearch.TangentConeVertex
