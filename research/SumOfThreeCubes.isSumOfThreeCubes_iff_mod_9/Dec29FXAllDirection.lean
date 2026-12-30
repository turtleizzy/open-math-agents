import Dec29FXAllScalar

/-! Injectivity of the small primitive directions and realization
at a prime congruent to two modulo three. -/
namespace ThreeCubesResearch.FX.AllMetric

open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

variable {v w : Vec} {p : ℕ}

def primitive (v : Vec) : Prop := ∃ u, dot u v = 1

theorem directions_injective (h1 : primitive v) (h2 : primitive w)
    (pv : 0 < v 2) (pw : 0 < w 2)
    (small : 2*sz v*sz w < (p:ℤ))
    (h : ∀ i j, (p:ℤ) ∣ v i * w j - v j * w i) :
    v = w := by
  have he (i j : Fin 3) : v i * w j = v j * w i := by
    by_contra hn
    have hlt : |v i * w j - v j * w i| < (p:ℤ) := by
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := add_le_add (pair v w i j) (pair v w j i)
        _ = _ := by ring
        _ < _ := small
    exact hlt.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn))
      ((dvd_abs ..).mpr (h i j)))
  obtain ⟨u,hu⟩ := h1
  obtain ⟨t,ht⟩ := h2
  have e (i : Fin 3) : w i = dot u w * v i := by
    calc
      _ = dot u v * w i := by rw [hu,one_mul]
      _ = _ := by
        unfold dot
        linear_combination u 0 * he 0 i + u 1 * he 1 i + u 2 * he 2 i
  have hmul : dot u w * dot t v = 1 := by
    rw [←ht]
    change dot u w * dot t v = t 0*w 0+t 1*w 1+t 2*w 2
    rw [e 0,e 1,e 2]
    unfold dot
    ring
  have hpos : 0 < dot u w := by
    by_contra! hn
    exact pw.not_ge ((e 2).le.trans (mul_nonpos_of_nonpos_of_nonneg hn pv.le))
  have hu1 := Int.le_of_dvd (by decide : (0:ℤ) < 1) (show dot u w ∣ 1 from ⟨_,hmul.symm⟩)
  have hst : dot u w = 1 := by omega
  funext i
  rw [e i,hst,one_mul]

variable [Fact p.Prime]

theorem cube_root_prime (hp : p % 3 = 2) (b : ZMod p) (hb : b ≠ 0) :
    ∃ z : ZMod p, z^3=b ∧ z ≠ 0 := by
  let e := 2*(p/3)+1
  refine ⟨b^e,?_,pow_ne_zero _ hb⟩
  have he : e*3=(p-1)*2+1 := by unfold e; omega
  rw [←pow_mul,he,pow_succ,pow_mul,ZMod.pow_card_sub_one_eq_one hb,one_pow,one_mul]

theorem realize (hp : p % 3 = 2) (hp2 : (2 : ZMod p) ≠ 0)
    (n a b : ZMod p) (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y z : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
             x^3+y^3+z^3=n ∧ x^2=a^2*z^2 ∧ y^2=b^2*z^2 := by
  obtain ⟨r,hr,hr2,hs⟩ : ∃ r : ZMod p, r ≠ 0 ∧ r^2=a^2 ∧ r^3+b^3+1 ≠ 0 := by
    by_cases h : a^3+b^3+1 = 0
    · refine ⟨-a,neg_ne_zero.mpr ha,by ring,?_⟩
      intro hn'
      apply mul_ne_zero hp2 (pow_ne_zero 3 ha)
      linear_combination h - hn'
    · exact ⟨a,ha,rfl,h⟩
  obtain ⟨z,hz,hz'⟩ := cube_root_prime hp _ (div_ne_zero hn hs)
  refine ⟨r*z,b*z,z,mul_ne_zero hr hz',mul_ne_zero hb hz',hz',?_,?_,mul_pow _ _ _⟩
  · calc
      _ = z^3*(r^3+b^3+1) := by ring
      _ = n := by rw [hz,div_mul_cancel₀ _ hs]
  · rw [mul_pow,hr2]

#print axioms directions_injective
#print axioms cube_root_prime
#print axioms realize

end ThreeCubesResearch.FX.AllMetric
