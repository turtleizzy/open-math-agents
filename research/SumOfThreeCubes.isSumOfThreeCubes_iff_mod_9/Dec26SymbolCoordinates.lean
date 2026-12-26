import Dec26SymbolDescent

/-! For coordinates coming from a pair of cubes, the square of the
normalized Eisenstein factor is rational modulo each inert prime of the
coefficient. The product formula therefore detects the parity at two. -/
namespace ThreeCubesResearch.InertSymbol
open EisensteinResidual EisensteinCube InertResidualFactors QuadraticAlgebra DyadicNorm
variable {l : List ℕ}

def Factors (l : List ℕ) (D : ℤ) : Prop := ∀ q∈l, Inert q ∧ (q:ℤ)∣D

theorem even_coord {a b D L t : ℤ} (hD : D≠0) (good : Cubic (2::l) D) (aux : Factors l (D*t^3))
    (hab : IsCoprime a b) (h3 : ¬3∣Q a b) (him : 3∣b)
    (cop : IsCoprime (Q a b) L) (eq : Q a b*L=D*t^3)
    (trace : L∣9*(2*a-b)*b) : (2:ℤ)∣b := by
  have hl : ∀ q∈2::l, Inert q := by
    rw [List.forall_mem_cons]
    exact ⟨⟨Nat.prime_two,rfl⟩,fun q hq => (aux q hq).1⟩
  apply product_parity (product_coord hD good hab h3 him cop eq hl)
  intro q hq
  obtain ⟨iq,dq⟩ := aux q hq
  have qp := Nat.prime_iff_prime_int.mp iq.1
  have hn := qp.coprime_iff_not_dvd.mp (inert_coprime iq.1 iq.2 hab)
  have qt : ¬(q:ℤ)∣3 := by
    intro h
    have hx : q∣3 := by exact_mod_cast h
    have e := (Nat.prime_dvd_prime_iff_eq iq.1 Nat.prime_three).mp hx
    have := iq.2
    omega
  have dl := (qp.dvd_or_dvd (show (q:ℤ)∣Q a b*L from eq.symm ▸ dq)).resolve_left hn
  have dt : (q:ℤ)∣3^2*((2*a-b)*b) := by
    rw [show (3:ℤ)^2*((2*a-b)*b)=9*(2*a-b)*b by ring]
    exact dvd_trans dl trace
  refine ⟨iq,?_,?_⟩
  · rw [norm_formula];exact hn
  · have hx : ((⟨a,b⟩:Eis)*⟨a,b⟩).im = (2*a-b)*b := by simp; ring
    rw [hx]
    exact (qp.dvd_or_dvd dt).resolve_left (fun h => qt (qp.dvd_of_dvd_pow h))

theorem normal {a b D t : ℤ} (good : Cubic (2::l) D) (aux : Factors l (D*t^3)) (hd : TwoClass D)
    (hab : IsCoprime a b) (hs : ¬3∣a+b)
    (eq : a^3+b^3=D*t^3) : 2 ∣ a+b := by
  have nz : D ≠ 0 := by unfold TwoClass at hd; omega
  have hc : IsCoprime (-b) (a-b) := by
    obtain ⟨u,v,hu⟩ := hab
    exact ⟨-u-v,u,by linear_combination hu⟩
  have hq : Q (-b) (a-b) = Q a b := by unfold Q;ring
  have ht : ¬3∣Q (-b) (a-b) := by
    rw [hq]
    intro h
    have e : (3:ℤ)∣(a+b)^2 :=
      (show (a+b)^2=Q a b+3*(a*b) by unfold Q;ring).symm ▸
        (dvd_add h (dvd_mul_right 3 (a*b)))
    exact hs (Int.prime_three.dvd_of_dvd_pow e)
  have cp : IsCoprime (Q (-b) (a-b)) (a+b) := by rw [hq];exact (sum_coprime hab hs).symm
  have hp : Q (-b) (a-b)*(a+b)=D*t^3 := by rw [hq]; unfold Q;linear_combination eq
  have hz := even_coord nz good aux hc ht (normal_mod hd hs eq) cp hp
    (show a+b ∣ 9*(2*(-b)-(a-b))*(a-b) from ⟨-9*(a-b),by ring⟩)
  omega

theorem ramified {a b D t : ℤ} (good : Cubic (2::l) D) (aux : Factors l (D*t^3)) (hd : TwoClass D)
    (hab : IsCoprime a b) (hs : 3∣a+b)
    (eq : a^3+b^3=D*t^3) : 2 ∣ a+b := by
  have nz : D ≠ 0 := by unfold TwoClass at hd; omega
  have hn : ¬3∣D := by unfold TwoClass at hd; omega
  obtain ⟨s,hs⟩ := hs
  have hb : b=3*s-a := by omega
  have ca : IsCoprime a s := by
    obtain ⟨u,v,hu⟩ := hab
    rw [hb] at hu
    exact ⟨u-v,3*v,by linear_combination hu⟩
  have ua : ¬3∣a := by
    intro h
    have h1 : (3:ℤ)∣1 := by
      obtain ⟨u,v,hu⟩ := hab
      rw [←hu]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right (show (3:ℤ)∣b by omega) _)
    omega
  have cp : IsCoprime (a-s) s := by
    obtain ⟨u,v,hu⟩ := ca
    exact ⟨u,u+v,by linear_combination hu⟩
  have ht : ¬3∣Q (a-s) s := by
    intro h
    have h' : (3:ℤ)∣a^2 := by
      rw [show a^2 = Q (a-s) s+3*(a*s-s^2) by unfold Q;ring]
      exact dvd_add h (dvd_mul_right _ _)
    exact ua (Int.prime_three.dvd_of_dvd_pow h')
  have cp' : IsCoprime (Q (a-s) s) s := by
    obtain ⟨u,v,hu⟩ := ca.pow_left (m:=2)
    exact ⟨u,v+3*u*(a-s),by unfold Q;linear_combination hu⟩
  have cop : IsCoprime (Q (a-s) s) (9*s) := by
    have h3 := (Int.prime_three.coprime_iff_not_dvd.mpr ht).symm
    exact (h3.pow_right (n:=2)).mul_right cp'
  have he : Q (a-s) s*(9*s)=D*t^3 := by
    rw [hb] at eq
    unfold Q
    linear_combination eq
  have dt : 3∣t := by
    have h : (3:ℤ)∣D*t^3 := by rw [←he];exact dvd_mul_of_dvd_right (by omega) _
    exact Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd h).resolve_left hn)
  obtain ⟨u,hu⟩ := dt
  have es : Q (a-s) s*s=3*(D*u^3) := by
    apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
    rw [hu] at he
    linear_combination he
  have st : (3:ℤ)∣s := (Int.prime_three.dvd_or_dvd
    (show (3:ℤ)∣Q (a-s) s*s from ⟨_,es⟩)).resolve_left ht
  have hz := even_coord nz good aux cp ht st cop he
    (show 9*s ∣ 9*(2*(a-s)-s)*s from ⟨2*(a-s)-s,by ring⟩)
  omega

theorem primitive {a b D t : ℤ} (good : Cubic (2::l) D) (aux : Factors l (D*t^3)) (hd : TwoClass D)
    (hab : IsCoprime a b) (eq : a^3+b^3=D*t^3) : 2 ∣ a+b := by
  by_cases hs : 3 ∣ a+b
  · exact ramified good aux hd hab hs eq
  · exact normal good aux hd hab hs eq

end ThreeCubesResearch.InertSymbol
