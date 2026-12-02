import PrimitiveChordCoordinates

/-! The two-endpoint polar test applies to arbitrary witnesses of distinct
prime denominators on an unrepresented integral level. -/
namespace ThreeCubesResearch.PrimeChordPolarTest
open CubicPath CubeDescentFamily FinitePrimeChords PrimitiveChordCoordinates SumOfThreeCubes

theorem test {m : ℤ} {p r : ℕ} {P Q : Vector} (no : ¬IsSumOfThreeCubes m)
    (pp : p.Prime) (rp : r.Prime) (pr : p≠r)
    (hp : total P=m*(p:ℤ)^3) (hq : total Q=m*(r:ℤ)^3) :
    ∃ (g : ℤ) (V : Vector) (A : Point ℤ),g≠0 ∧ IsCoprime g ((p:ℤ)*r) ∧
      PrimitiveDirection V ∧ (∀i,(r:ℤ)*P i-(p:ℤ)*Q i=g*V i) ∧
      (∀i,3*chord m (pack P p) (pack Q r) i=g^3*A i) ∧ On m A ∧ A 3≠0 ∧
      total V=(p:ℤ)*r*A 3 ∧
      (∀k : ℤ,k∣A 3 → IsCoprime k ((p:ℤ)^2*r) →
        ((∀i : Fin 3,k∣A i.castSucc) ↔ k∣3*polar V P)) ∧
      (IsCoprime (A 3) ((p:ℤ)^2*r) → ¬ A 3∣3*polar V P) := by
  have pn : (p:ℤ)≠0 := by exact_mod_cast pp.ne_zero
  have rn : (r:ℤ)≠0 := by exact_mod_cast rp.ne_zero
  have cop := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes pp rp).mpr pr)
  obtain ⟨i,ip⟩ := primitive_coord no pn hp
  obtain ⟨j,jr⟩ := primitive_coord no rn hq
  have ci := (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr ip
  have cj := (Nat.prime_iff_prime_int.mp rp).coprime_iff_not_dvd.mpr jr
  have ni : (r:ℤ)*P i-(p:ℤ)*Q i≠0 := fun z =>
    ip (cop.dvd_of_dvd_mul_left ⟨Q i,sub_eq_zero.mp z⟩)
  obtain ⟨U,V,x,y,prim,px,ry,ne,hP,hQ⟩ :=
    integral_line_of_coprime_denominators P Q cop ci cj ni
  let g := (r:ℤ)*x-(p:ℤ)*y
  have gn : g≠0 := by dsimp [g];intro eq;exact ne (by linear_combination -eq)
  have gd : IsCoprime g (p:ℤ) := IsCoprime.sub_mul_left_left_iff.mpr (cop.mul_right px).symm
  have ge : IsCoprime g (r:ℤ) := IsCoprime.mul_sub_left_left_iff.mpr (cop.symm.mul_right ry).symm
  have diff (i : Fin 3) : (r:ℤ)*P i-(p:ℤ)*Q i=g*V i := by
    rw [hP i,hQ i];dsimp [g];ring
  obtain ⟨A,hA,on,fv,data⟩ := coordinates pn rn gn (gd.mul_right ge) hp hq diff
  have affine : A 3≠0 := by
    intro z
    have raw := hA 3
    rw [z,mul_zero] at raw
    exact finite no pn rn cop hp hq ((mul_eq_zero.mp raw).resolve_left (by decide))
  refine ⟨g,V,A,gn,gd.mul_right ge,prim,diff,hA,on,affine,fv,
    fun k ks away => (polar_divisor prim ks away data).symm,?_⟩
  intro away divides
  exact no (integral on affine ((polar_divisor prim (dvd_refl _) away data).mp divides))

#print axioms test
end ThreeCubesResearch.PrimeChordPolarTest
