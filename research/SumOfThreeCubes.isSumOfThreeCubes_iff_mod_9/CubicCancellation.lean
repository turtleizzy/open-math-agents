import PrimeDenominatorClasses
import ProjectiveResultant

/-! In a normalized family with irreducible cubic denominator, a coordinate
with constant rational value would force an integral point. Thus every
coordinate has bounded common factors with the denominator on primitive
inputs. -/

namespace ThreeCubesResearch.CubicCancellation

open CubicPath TangentPencil PrimeDenominatorForms Polynomial SumOfThreeCubes

noncomputable def cubic (a b c d : ℤ) : ℤ[X] := C a*X^3+C b*X^2+C c*X+C d

private theorem mapped (a b c d : ℤ) :
    (cubic a b c d).map (Int.castRingHom ℚ) = polynomial a b c d := by
  simp [cubic,polynomial]

private theorem deg_le (a b c d : ℤ) : (cubic a b c d).natDegree ≤ 3 := by
  unfold cubic
  compute_degree

private theorem deg_eq {a : ℤ} (ha : a≠0) (b c d : ℤ) :
    (cubic a b c d).natDegree = 3 := by unfold cubic; compute_degree!

private theorem constant_ratio {a b c d e f g h : ℤ} (ha : a≠0) (hc : IsCoprime a d)
    (hdvd : polynomial a b c d ∣ polynomial e f g h) :
    ∃ m : ℤ, polynomial e f g h = C (m:ℚ)*polynomial a b c d := by
  obtain ⟨s,hs⟩ := hdvd
  by_cases hz : s=0
  · exact ⟨0,by simp [hs,hz]⟩
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha
  have hd : (polynomial a b c d).natDegree=3 := by unfold polynomial; compute_degree!
  have hl : (polynomial e f g h).natDegree≤3 := by unfold polynomial; compute_degree
  rw [hs,natDegree_mul (by intro w; simp [w] at hd) hz,hd] at hl
  obtain ⟨r,hr⟩ := natDegree_eq_zero.mp (show s.natDegree=0 by omega)
  rw [← hr,mul_comm] at hs
  have he := congrArg (fun z : ℚ[X] => z.coeff 3) hs
  have hh := congrArg (fun z : ℚ[X] => z.eval 0) hs
  simp only [polynomial,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at he
  norm_num at he
  simp [polynomial] at hh
  obtain ⟨u,v,huv⟩ := hc
  have hq : (u:ℚ)*a+v*d=1 := by exact_mod_cast huv
  have hm : ((u*e+v*h:ℤ):ℚ)=r := by
    push_cast
    linear_combination (u:ℚ)*he+(v:ℚ)*hh+r*hq
  exact ⟨u*e+v*h,hm.symm ▸ hs⟩

theorem endpoint_coprime {a b c d e f g h : ℤ} (ha : a≠0) (hc : IsCoprime a d)
    (hi : Irreducible (polynomial a b c d)) (hsep : e*d≠a*h) :
    IsCoprime (polynomial a b c d) (polynomial e f g h) := by
  apply hi.coprime_iff_not_dvd.2
  intro hd
  obtain ⟨m,eqn⟩ := constant_ratio ha hc hd
  have he := congrArg (fun z : ℚ[X] => z.coeff 3) eqn
  have hh := congrArg (fun z : ℚ[X] => z.eval 0) eqn
  simp only [polynomial,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at he
  norm_num at he
  simp [polynomial] at hh
  apply hsep
  exact_mod_cast (show (e:ℚ)*d=(a:ℚ)*h by linear_combination (d:ℚ)*he-(a:ℚ)*hh)

private theorem other_coordinates {d b c : ℚ[X]} {m : ℚ} (hm : m≠0)
    (hirr : Irreducible d) (hd : d.natDegree=3) (eqn : b^3+c^3=C m*d^3) :
    d ∣ b ∧ d ∣ c := by
  have dvd' {x y : ℚ[X]} (he : x^3+y^3=C m*d^3) (h : d ∣ x) : d ∣ y := by
    apply hirr.prime.dvd_of_dvd_pow (n:=3)
    have hs : d ∣ x^3+y^3 := by rw [he]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
    exact (dvd_add_right (h.trans (dvd_pow_self _ (by decide : 3≠0)))).mp hs
  by_contra! h
  by_cases hb : d ∣ b
  · exact h hb (dvd' eqn hb)
  have hc : ¬d ∣ c := fun hc => hb (dvd' (by rw [add_comm]; exact eqn) hc)
  have heq : C (-m)*d^3+C (1:ℚ)*b^3+C (1:ℚ)*c^3=0 := by
    simp only [map_neg,map_one,one_mul]
    linear_combination eqn
  have q := Polynomial.flt_catalan (p:=3) (q:=3) (r:=3) (by decide) (by decide) (by decide)
    (by decide) (by norm_num : (3:ℚ)≠0) (by norm_num) (by norm_num)
    hirr.ne_zero (show b≠0 by rintro rfl; exact hb (dvd_zero _))
    (show c≠0 by rintro rfl; exact hc (dvd_zero _))
    (hirr.coprime_iff_not_dvd.2 hb) (neg_ne_zero.mpr hm) one_ne_zero one_ne_zero heq
  omega

private theorem no_fixed_coordinate {n : ℤ} {a b c d : ℚ[X]}
    (hn : ¬IsSumOfThreeCubes n) (hirr : Irreducible d) (hd : d.natDegree=3)
    (hA : d ∣ a → ∃ x : ℤ, a=C (x:ℚ)*d)
    (hB : d ∣ b → ∃ y : ℤ, b=C (y:ℚ)*d)
    (hC : d ∣ c → ∃ z : ℤ, c=C (z:ℚ)*d)
    (eqn : a^3+b^3+c^3=C (n:ℚ)*d^3) : IsCoprime d a := by
  apply hirr.coprime_iff_not_dvd.2
  intro h
  obtain ⟨x,hx⟩ := hA h
  have hm : (n:ℚ)-(x:ℚ)^3≠0 := by
    intro e
    exact hn ⟨x,0,0,by simpa using (show n=x^3 by exact_mod_cast sub_eq_zero.mp e)⟩
  have e2 : b^3+c^3=C ((n:ℚ)-(x:ℚ)^3)*d^3 := by
    rw [hx] at eqn; simp only [map_sub,map_pow]
    linear_combination eqn
  obtain ⟨hb,hc⟩ := other_coordinates hm hirr hd e2
  obtain ⟨y,hy⟩ := hB hb
  obtain ⟨z,hz⟩ := hC hc
  rw [hx,hy,hz] at eqn
  have he : C ((x:ℚ)^3+(y:ℚ)^3+(z:ℚ)^3-(n:ℚ))*d^3=0 := by
    simp only [map_sub,map_add,map_pow]; linear_combination eqn
  have he' := C_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero 3 hirr.ne_zero))
  exact hn ⟨x,y,z,by exact_mod_cast (sub_eq_zero.mp he').symm⟩

private theorem eval_cubic (a b c d u v : ℤ) :
    ProjectiveResultant.value (cubic a b c d) u v = form a b c d u v := by
  unfold ProjectiveResultant.value cubic form
  simp only [homogenize_add,homogenize_C_mul,homogenize_C,
    homogenize_X_pow (show 3≤3 by decide),homogenize_X_pow (show 2≤3 by decide),
    homogenize_X (show 3≠0 by decide),map_add,map_mul,map_pow,MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  simp [mul_assoc]

noncomputable def coordinates (A B C D : Point ℤ) (i : Fin 4) :=
  polynomial (A i) (B i) (C i) (D i)

/-- The surface equation holds as a polynomial identity and every numerator
is coprime to the irreducible denominator over the rational numbers. -/
theorem coordinate_coprime {n : ℤ} (hNI : ¬IsSumOfThreeCubes n) (A B C D : Point ℤ)
    (ha : A 3≠0) (hcop : IsCoprime (A 3) (D 3)) (hirr : Irreducible (coordinates A B C D 3))
    (hon : ∀ u v : ℤ, On n (atBinary A B C D u v)) :
    let q := coordinates A B C D
    On (Polynomial.C (n:ℚ)) q ∧ ∀ i : Fin 3, IsCoprime (q 3) (q i.castSucc) := by
  let z (i : Fin 4) := cubic (A i) (B i) (C i) (D i)
  let q (i : Fin 4) := polynomial (A i) (B i) (C i) (D i)
  have hmap (i) : (z i).map (Int.castRingHom ℚ)=q i := mapped _ _ _ _
  have hdz : (z 3).natDegree=3 := deg_eq ha _ _ _
  have hdq : (q 3).natDegree=3 := by
    rw [← hmap,natDegree_map_eq_of_injective Int.cast_injective,hdz]
  have qr (i : Fin 4) : q 3 ∣ q i → ∃ r : ℤ, q i=Polynomial.C (r:ℚ)*q 3 :=
    constant_ratio ha hcop
  have e : z 0^3+z 1^3+z 2^3=Polynomial.C n*z 3^3 := Polynomial.funext (fun t => by
    simpa [z,cubic,On,atBinary] using hon t 1)
  have eqn : q 0^3+q 1^3+q 2^3=Polynomial.C (n:ℚ)*q 3^3 := by
    simpa only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,
      map_C,hmap,Int.coe_castRingHom] using congrArg (Polynomial.map (Int.castRingHom ℚ)) e
  have cop (i : Fin 3) : IsCoprime (q 3) (q i.castSucc) := by
    fin_cases i
    · exact no_fixed_coordinate hNI hirr hdq (qr 0) (qr 1) (qr 2) eqn
    · change IsCoprime (q 3) (q 1)
      exact no_fixed_coordinate hNI hirr hdq (qr 1) (qr 2) (qr 0) (by linear_combination eqn)
    · change IsCoprime (q 3) (q 2)
      exact no_fixed_coordinate hNI hirr hdq (qr 2) (qr 0) (qr 1) (by linear_combination eqn)
  exact ⟨eqn,cop⟩

/-- One nonzero integer bounds common factors of each numerator with
the denominator throughout a given primitive pencil. -/
theorem bound_of_coordinates (A B C D : Point ℤ) (ha : A 3≠0)
    (cop : ∀ i : Fin 3, IsCoprime (coordinates A B C D 3) (coordinates A B C D i.castSucc)) :
    ∃ R : ℤ, R≠0 ∧ ∀ u v k : ℤ, IsCoprime u v → k ∣ atBinary A B C D u v 3 →
        ∀ i : Fin 3, k ∣ atBinary A B C D u v i.castSucc → k ∣ R := by
  let z (i : Fin 4) := cubic (A i) (B i) (C i) (D i)
  let q (i : Fin 4) := polynomial (A i) (B i) (C i) (D i)
  have hmap (i) : (z i).map (Int.castRingHom ℚ)=q i := mapped _ _ _ _
  have hdz : (z 3).natDegree=3 := deg_eq ha _ _ _
  let r (i : Fin 3) := resultant (z 3) (z i.castSucc) 3 3
  have bind (i : Fin 3) (u v k : ℤ) (huv : IsCoprime u v)
      (hD : k ∣ atBinary A B C D u v 3) (hN : k ∣ atBinary A B C D u v i.castSucc) :
      r i≠0 ∧ k ∣ r i := by
    apply ProjectiveResultant.bound (z 3) (z i.castSucc) hdz (deg_le _ _ _ _) (by simpa only [hmap] using (show IsCoprime (q 3) (q i.castSucc) from cop i)) _ _ _ huv
    · simpa only [z,eval_cubic,atBinary,form] using hD
    · simpa only [z,eval_cubic,atBinary,form] using hN
  have nz (i : Fin 3) : r i≠0 := (bind i 1 0 1 isCoprime_one_left (one_dvd _) (one_dvd _)).1
  refine ⟨∏ i, r i,Finset.prod_ne_zero_iff.2 (fun i _ => nz i),?_⟩
  intro u v k huv hD i hN
  exact (bind i u v k huv hD hN).2.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- At primitive parameter pairs a fixed, nonzero integer bounds every
common divisor of the denominator with each of the three numerators. -/
theorem bounded_family {n : ℤ} (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hNI : ¬IsSumOfThreeCubes n) :
    ∃ (A B C D : Point ℤ) (R : ℤ), R≠0 ∧ A 3≠0 ∧ IsCoprime (A 3) (D 3) ∧
      Irreducible (polynomial (A 3) (B 3) (C 3) (D 3)) ∧
      (∀ u v : ℤ, On n (atBinary A B C D u v)) ∧
      ∀ u v k : ℤ, IsCoprime u v → k ∣ atBinary A B C D u v 3 →
        ∀ i : Fin 3, k ∣ atBinary A B C D u v i.castSucc → k ∣ R := by
  obtain ⟨A,B,C,D,ha,hcop,hirr,hon⟩ := family_of_admissible hn hNI
  obtain ⟨_,cop⟩ := coordinate_coprime hNI A B C D ha hcop hirr hon
  obtain ⟨R,hR,hdiv⟩ := bound_of_coordinates A B C D ha cop
  exact ⟨A,B,C,D,R,hR,ha,hcop,hirr,hon,hdiv⟩

theorem prime_parameters {a b c d u v : ℤ} {p : ℕ} (hp : p.Prime)
    (h : form a b c d u v=p) : IsCoprime u v := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
  apply Nat.coprime_of_dvd
  intro q hq hqu hqv
  obtain ⟨U,hu⟩ : (q:ℤ) ∣ u := Int.natAbs_dvd_natAbs.mp (by simpa using hqu)
  obtain ⟨V,hv⟩ : (q:ℤ) ∣ v := Int.natAbs_dvd_natAbs.mp (by simpa using hqv)
  have he : (q:ℤ)^3 ∣ (p:ℤ) := by
    refine ⟨form a b c d U V,?_⟩
    rw [← h,hu,hv]; unfold form; ring
  have hn : q^3 ∣ p := by exact_mod_cast he
  have qp := (Nat.prime_dvd_prime_iff_eq hq hp).1 ((dvd_pow_self q (by decide : 3≠0)).trans hn)
  subst q
  have hl := Nat.le_of_dvd hp.pos hn
  have h1 := hp.one_lt
  nlinarith [Nat.mul_le_mul_left p (show 2≤p by omega),sq_nonneg (p:ℤ)]

/-- With the binary-cubic prime-values input, a counterexample would have
prime-denominator representations in lowest terms in each individual
coordinate, with arbitrarily large primes. -/
theorem prime_coordinates (primeValues : BinaryCubicPrimeValues) {n : ℤ}
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (hNI : ¬IsSumOfThreeCubes n) (L : ℕ) :
    ∃ (p : ℕ) (x y z : ℤ), p.Prime ∧ L<p ∧
      x^3+y^3+z^3=n*(p:ℤ)^3 ∧ ¬(p:ℤ) ∣ x ∧ ¬(p:ℤ) ∣ y ∧ ¬(p:ℤ) ∣ z := by
  obtain ⟨A,B,C,D,R,hR,ha,hcop,hirr,repr,bound⟩ := bounded_family hn hNI
  obtain ⟨p,u,v,hp,hl,he⟩ := primeValues _ _ _ _ ha hcop hirr (max L R.natAbs)
  have high := (le_max_right L R.natAbs).trans_lt hl
  have huv := prime_parameters hp he
  let W := atBinary A B C D u v
  have hden : W 3=p := he
  have hon : W 0^3+W 1^3+W 2^3=n*W 3^3 := repr u v
  rw [hden] at hon
  have divides (i : Fin 3) : ¬(p:ℤ) ∣ W i.castSucc := by
    intro hi
    have hpD : (p:ℤ) ∣ W 3 := hden.symm ▸ dvd_refl _
    have hpR := bound u v p huv hpD i hi
    have hnR : p ∣ R.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hpR
    exact (not_le_of_gt high) (Nat.le_of_dvd (Int.natAbs_pos.mpr hR) hnR)
  exact ⟨p,W 0,W 1,W 2,hp,(le_max_left _ _).trans_lt hl,hon,divides 0,divides 1,divides 2⟩

/-- A potential counterexample produces prime-denominator points in any
allowed unit class and each coordinate stays in lowest terms. -/
theorem prime_coordinates_in_class (pv : PrimeDenominatorClasses.TranslatedPrimeValues) {n : ℤ}
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (hNI : ¬IsSumOfThreeCubes n)
    (M : ℕ) (hm : M≠0) (hφ : M.totient.Coprime 3) (r : (ZMod M)ˣ) (L : ℕ) :
    ∃ (p : ℕ) (x y z : ℤ), p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧
      x^3+y^3+z^3=n*(p:ℤ)^3 ∧ ¬(p:ℤ) ∣ x ∧ ¬(p:ℤ) ∣ y ∧ ¬(p:ℤ) ∣ z := by
  obtain ⟨A,B,C,D,R,hR,ha,hcop,hirr,repr,bound⟩ := bounded_family hn hNI
  obtain ⟨p,u,v,hp,hl,hclass,he⟩ :=
    PrimeDenominatorClasses.form_prime_in_class pv ha hcop hirr M hm hφ r (max L R.natAbs)
  have huv := prime_parameters hp he
  let W := atBinary A B C D u v
  have hden : W 3=p := he
  have hon : W 0^3+W 1^3+W 2^3=n*W 3^3 := repr u v
  rw [hden] at hon
  have divides (i : Fin 3) : ¬(p:ℤ) ∣ W i.castSucc := by
    intro hi
    have hpD : (p:ℤ) ∣ W 3 := hden.symm ▸ dvd_refl _
    have hpR := bound u v p huv hpD i hi
    have hnR : p ∣ R.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hpR
    exact (not_le_of_gt ((le_max_right _ _).trans_lt hl)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hR) hnR)
  exact ⟨p,W 0,W 1,W 2,hp,(le_max_left _ _).trans_lt hl,hclass,hon,divides 0,divides 1,divides 2⟩

end ThreeCubesResearch.CubicCancellation
