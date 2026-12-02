import PolynomialDenominators
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Selecting a rational point that avoids the three coordinate lines at
infinity after reduction at every prime. The input is a polynomial family
with no fixed denominator prime and no common geometric root of its
denominator and the product of its three numerators. -/

namespace ThreeCubesResearch.FlexAvoidance

open Polynomial CubicPath

theorem select (D : ℤ[X]) (M : ℕ) (hM : M ≠ 0)
    (hD : ∀ p : ℕ, p.Prime → ∃ s : ℤ, ¬(p:ℤ) ∣ D.eval s) :
    ∃ t : ℤ, IsCoprime (M:ℤ) (D.eval t) := by
  classical
  let S := {p // p ∈ M.primeFactors}
  have prime (i : S) := Nat.prime_of_mem_primeFactors i.property
  choose s hs using fun i : S => hD i.val (prime i)
  let residue (i : S) := ((s i : ℤ) : ZMod i.val).val
  have pp : Set.Pairwise (Finset.univ : Finset S) (fun (i j : S) => Nat.Coprime i.val j.val) := by
    exact fun i _ j _ h => (Nat.coprime_primes (prime i) (prime j)).2 (fun e => h (Subtype.ext e))
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset residue (fun i : S => i.val) Finset.univ
    (fun i _ => (prime i).ne_zero) pp
  refine ⟨t,?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p hp hpM hpd
  let i : S := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpM,hM⟩⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hnat : t ≡ residue i [MOD p] := ht i (Finset.mem_univ i)
  have he : (t:ℤ) ≡ s i [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).1
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).2 hnat
    simpa [residue,i] using hcast
  have hv : D.eval (t:ℤ) ≡ D.eval (s i) [ZMOD (p:ℤ)] :=
    Int.modEq_of_dvd (he.dvd.trans (sub_dvd_eval_sub _ _ D))
  apply hs i
  exact hv.dvd_iff.mp (Int.natAbs_dvd_natAbs.mp (by simpa using hpd))

/-- A polynomial denominator with no fixed prime divisor and a numerator
coprime to it over ℚ have simultaneously coprime integer values after
avoiding any prescribed modulus. -/
theorem specialize (D H : ℤ[X]) (m : ℤ) (hm : m ≠ 0)
    (hD : ∀ p : ℕ, p.Prime → ∃ s : ℤ, ¬(p:ℤ) ∣ D.eval s)
    (hc : IsCoprime (D.map (Int.castRingHom ℚ)) (H.map (Int.castRingHom ℚ)))
    (hd : D.natDegree≠0 ∨ H.natDegree≠0) :
    ∃ t : ℤ, D.eval t ≠ 0 ∧ IsCoprime (D.eval t) (m*H.eval t) := by
  let φ := Int.castRingHom ℚ
  have hi : Function.Injective φ := Int.cast_injective
  let R := resultant D H
  have hR : R≠0 := by
    have he := resultant_ne_zero _ _ hc
    have hdeg (A : ℤ[X]) : (A.map φ).natDegree = A.natDegree := natDegree_map_eq_of_injective hi A
    change resultant (D.map φ) (H.map φ) (D.map φ).natDegree (H.map φ).natDegree ≠ 0 at he
    rw [hdeg,hdeg,resultant_map_map] at he
    intro hz
    exact he (by change φ R=0; rw [hz,map_zero])
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant D H le_rfl le_rfl hd
  let M := 2*m*R
  have hM : M.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) hm) hR)
  obtain ⟨t,ht⟩ := select D M.natAbs hM hD
  have hMD : IsCoprime M (D.eval t) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast] at ht
    exact Int.isCoprime_iff_gcd_eq_one.2 ht
  have hd2 := hMD.of_mul_left_left.of_mul_left_left
  refine ⟨t,fun hz => ?_,?_⟩
  · have e : IsCoprime (2 : ℤ) 0 := hz ▸ hd2
    norm_num [Int.isCoprime_iff_gcd_eq_one] at e
  have hDm : IsCoprime (D.eval t) m := hMD.of_mul_left_left.of_mul_left_right.symm
  have hDR : IsCoprime (D.eval t) R := hMD.of_mul_left_right.symm
  obtain ⟨x,y,hexy⟩ := hDR
  have hab := congrArg (eval t) he
  simp only [eval_add,eval_mul,eval_C] at hab
  apply hDm.mul_right
  exact ⟨x+y*A.eval t,y*B.eval t,by linear_combination hexy + y*hab⟩


private theorem common_bound (D H : ℤ[X]) (hn : D≠0)
    (hc : IsCoprime (D.map (Int.castRingHom ℚ)) (H.map (Int.castRingHom ℚ))) :
    ∃ R : ℤ, R≠0 ∧ ∀ p t : ℤ, p ∣ D.eval t → p ∣ H.eval t → p ∣ R := by
  by_cases hd : D.natDegree=0
  · obtain ⟨r,rfl⟩ := natDegree_eq_zero.mp hd
    exact ⟨r,by rintro rfl; simp at hn,fun p t h _ => by simpa using h⟩
  let φ := Int.castRingHom ℚ
  have hi : Function.Injective φ := Int.cast_injective
  have h := resultant_ne_zero _ _ hc
  change resultant (D.map φ) (H.map φ) (D.map φ).natDegree (H.map φ).natDegree ≠ 0 at h
  rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,resultant_map_map] at h
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant D H le_rfl le_rfl (Or.inl hd)
  refine ⟨resultant D H,fun e => h (by rw [e,map_zero]),?_⟩
  intro p t hp hq
  have hid := congrArg (eval t) he
  simp only [eval_add,eval_mul,eval_C] at hid
  exact hid ▸ dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hq _)

noncomputable def numeratorProduct (F : Point ℤ[X]) : ℤ[X] := F 0*F 1*F 2

/-- An integral projective representative of a rational point with each
numerator coprime to the denominator, also avoiding a prescribed modulus. -/
def GoodCenter (n m : ℤ) : Prop :=
  ∃ Q : Point ℤ, On n Q ∧ Q 3≠0 ∧ IsCoprime (Q 3) (m*Q 0*Q 1*Q 2)

/-- The two affine endpoints can have different common scale factors. The
nonvanishing resultant ensures that all possible common coordinate primes
have been accounted for after simultaneous specialization. -/
theorem of_endpoints_avoid {n m a b : ℤ} (hm : m≠0) (E : ℤ[X]) (hE : E≠0) (F : Point ℤ[X]) (P Q : Point ℤ)
    (hF : ∀ t, On n (atParam F t)) (h0 : atParam F 0=scale a P)
    (h1 : atParam F 1=scale b Q) (ha : a≠0) (hb : b≠0)
    (hP : P 3≠0) (hcop : IsCoprime (P 3) (Q 3))
    (hgeom : IsCoprime ((F 3).map (Int.castRingHom ℚ))
      ((numeratorProduct F).map (Int.castRingHom ℚ))) :
    ∃ (t g : ℕ) (W : Point ℤ), g≠0 ∧ atParam F t=scale (g:ℤ) W ∧ E.eval (t:ℤ)≠0 ∧
      On n W ∧ W 3≠0 ∧ IsCoprime (W 3) (m*W 0*W 1*W 2) := by
  have hd : F 3≠0 := by
    intro h
    have e : (F 3).eval 0=a*P 3 := congrFun h0 3
    rw [h,eval_zero] at e
    exact mul_ne_zero ha hP e.symm
  obtain ⟨R,hR,hpR⟩ := common_bound _ _ hd hgeom
  let N := 2*m*R
  have hN : N.natAbs≠0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) hm) hR)
  obtain ⟨t,g,W,hg,hW,hNW,htE⟩ := PolynomialDenominators.simultaneous_avoid F N.natAbs hN E hE (by
    intro p hp
    have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using Nat.prime_of_mem_primeFactors hp)
    by_cases e : (p:ℤ) ∣ P 3
    · obtain ⟨u,v,huv⟩ := hcop
      exact ⟨1,b,Q,hb,by simpa using h1,fun e' => pp.not_dvd_one (huv ▸
        dvd_add (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_right e' _))⟩
    · exact ⟨0,a,P,ha,by simpa using h0,e⟩)
  have hcg : (g:ℤ)≠0 := by exact_mod_cast hg
  have hs : On n W := by
    have h := hF t
    rw [hW] at h
    unfold On scale at h
    apply mul_left_cancel₀ (pow_ne_zero 3 hcg)
    linear_combination h
  have hNW' : IsCoprime N (W 3) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast] at hNW
    exact Int.isCoprime_iff_gcd_eq_one.2 hNW
  have hmW := hNW'.of_mul_left_left.of_mul_left_right
  have hRW := hNW'.of_mul_left_right
  refine ⟨t,g,W,hg,hW,htE,hs,?_,?_⟩
  · intro e
    have ht2 : IsCoprime (2:ℤ) 0 := e ▸ hNW'.of_mul_left_left.of_mul_left_left
    norm_num [Int.isCoprime_iff_gcd_eq_one] at ht2
  have hc : IsCoprime (W 3) (W 0*W 1*W 2) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
    apply Nat.coprime_of_dvd
    intro p hp hpd hpm
    have get {x : ℤ} (h : p ∣ x.natAbs) : (p:ℤ) ∣ x :=
      Int.natAbs_dvd_natAbs.mp (by simpa using h)
    have heD : (F 3).eval (t:ℤ)=(g:ℤ)*W 3 := congrFun hW 3
    have ep := hpR p t (heD ▸ dvd_mul_of_dvd_right (get hpd) _)
    have prod : (numeratorProduct F).eval (t:ℤ)=(g:ℤ)^3*(W 0*W 1*W 2) := by
      simp only [numeratorProduct,eval_mul]
      change (atParam F t) 0*(atParam F t) 1*(atParam F t) 2=_
      rw [hW]; dsimp [scale]; ring
    have hpr := ep (prod ▸ dvd_mul_of_dvd_right (get hpm) _)
    obtain ⟨u,v,huv⟩ := hRW
    have hdiv : (p:ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hpr _)
      (dvd_mul_of_dvd_right (get hpd) _)
    exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast hdiv))
  convert hmW.symm.mul_right hc using 1; ring

theorem of_endpoints {n m a b : ℤ} (hm : m≠0) (F : Point ℤ[X]) (P Q : Point ℤ)
    (hF : ∀ t, On n (atParam F t)) (h0 : atParam F 0=scale a P)
    (h1 : atParam F 1=scale b Q) (ha : a≠0) (hb : b≠0)
    (hP : P 3≠0) (hcop : IsCoprime (P 3) (Q 3))
    (hgeom : IsCoprime ((F 3).map (Int.castRingHom ℚ))
      ((numeratorProduct F).map (Int.castRingHom ℚ))) :
    GoodCenter n m := by
  obtain ⟨_,_,W,_,_,_,hW,hd,hc⟩ :=
    of_endpoints_avoid hm 1 one_ne_zero F P Q hF h0 h1 ha hb hP hcop hgeom
  exact ⟨W,hW,hd,hc⟩

end ThreeCubesResearch.FlexAvoidance
