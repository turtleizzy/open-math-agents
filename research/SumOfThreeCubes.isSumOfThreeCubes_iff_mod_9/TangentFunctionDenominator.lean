import ProjectiveResultant
import PrimeDenominatorForms
import SpliceSupport

/-! A fixed rational function whose poles on a tangent pencil are supported
at its irreducible denominator cubic retains its pole at all sufficiently
large prime specializations. The numerator may have arbitrary degree. -/
namespace ThreeCubesResearch.TangentFunctionDenominator
open Polynomial PrimeDenominatorForms

noncomputable def numerator (N : ℤ[X]) (m : ℕ) (x y : ℤ) : ℤ :=
  MvPolynomial.eval ![x,y] (N.homogenize m)

/-- A reduced homogeneous numerator cannot cancel a sufficiently large
prime produced by the fixed cubic. -/
theorem persists {a b c d : ℤ} (ha : a≠0) (N : ℤ[X]) (m : ℕ) (hm : N.natDegree ≤ m)
    (hc : IsCoprime (polynomial a b c d) (N.map (Int.castRingHom ℚ))) :
    ∃ B : ℕ, ∀ (p : ℕ) (x y : ℤ), p.Prime → B<p → IsCoprime x y →
      (p:ℤ)∣form a b c d x y → ¬(p:ℤ)∣numerator N m x y := by
  let F : ℤ[X] := C a*X^3+C b*X^2+C c*X+C d
  have fm : F.map (Int.castRingHom ℚ)=polynomial a b c d := by simp [F,polynomial]
  have fn : F≠0 := by
    intro z
    have eq := congrArg (fun f : ℤ[X] => f.coeff 3) z
    simp only [F,coeff_add,coeff_C_mul_X_pow,coeff_mul_X,coeff_C,coeff_zero] at eq
    norm_num at eq
    exact ha eq
  obtain ⟨R,hr,bound⟩ := SpliceSupport.common_bound F N fn (fm ▸ hc)
  refine ⟨max R.natAbs a.natAbs,fun p x y hp larger prim hF hN => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let t : ZMod p := (x:ZMod p)/(y:ZMod p)
  let w : ℤ := (t.val:ℤ)
  have tw : (w:ZMod p)=t := by simp [w]
  have red (z : ℤ) : (z:ZMod p)=0 ↔ (p:ℤ)∣z := ZMod.intCast_zmod_eq_zero_iff_dvd z p
  have az : (a:ZMod p)≠0 := fun z => (Nat.not_le_of_lt
    (lt_of_le_of_lt (le_max_right ..) larger)) (Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natCast_dvd.1 ((red _).1 z)))
  have fz := (red _).2 hF
  have yz : (y:ZMod p)≠0 := by
    intro zero
    have xz : (x:ZMod p)=0 := by
      by_contra nonzero
      exact (mul_ne_zero az (pow_ne_zero 3 nonzero)) (by simpa [form,zero] using fz)
    obtain ⟨u,v,bez⟩ := prim
    have h := congrArg φ bez
    simpa [φ,xz,zero] using h
  have fw : (p:ℤ)∣F.eval w := by
    apply (red _).1
    simp [F,tw,t]
    field_simp
    simp only [form,Int.cast_add,Int.cast_mul,Int.cast_pow] at fz
    linear_combination fz
  have nw : (p:ℤ)∣N.eval w := by
    apply (red _).1
    have ce : φ ∘ ![x,y]=![(x:ZMod p),(y:ZMod p)] := by funext i; fin_cases i <;> rfl
    have zero := (red _).2 hN
    change φ (MvPolynomial.eval ![x,y] (N.homogenize m))=0 at zero
    rw [MvPolynomial.map_eval,ce,←homogenize_map,eval_homogenize ((natDegree_map_le).trans hm) _ yz] at zero
    have result := (mul_eq_zero.mp zero).resolve_right (pow_ne_zero m yz)
    have eq := Polynomial.eval_map_apply (p:=N) φ w
    change φ (N.eval w)=_
    rw [←eq,show φ w=t from tw]
    exact result
  have dv := Int.natCast_dvd.1 (bound p w fw nw)
  exact (Nat.not_le_of_lt (lt_of_le_of_lt (le_max_left ..) larger)) (Nat.le_of_dvd (Int.natAbs_pos.2 hr) dv)

/-- The exact denominator of a specialized pole of order k, as tested
against all integer clearing factors. -/
theorem clearing {p : ℕ} (hp : p.Prime) {A : ℤ} (hA : ¬(p:ℤ)∣A) (k : ℕ) (d : ℤ) :
    (∃ z : ℤ, (d:ℚ)*((A:ℚ)/(p:ℚ)^k)=z) ↔ (p:ℤ)^k∣d := by
  have pn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have cop : IsCoprime ((p:ℤ)^k) A := (pr.coprime_iff_not_dvd.2 hA).pow_left
  constructor
  · rintro ⟨z,hz⟩
    field_simp at hz
    have hi : d*A=(p:ℤ)^k*z := by exact_mod_cast hz
    exact cop.dvd_of_dvd_mul_right (hi ▸ dvd_mul_right _ _)
  · rintro ⟨q,rfl⟩
    refine ⟨q*A,?_⟩
    push_cast
    field_simp

#print axioms persists
#print axioms clearing
end ThreeCubesResearch.TangentFunctionDenominator
