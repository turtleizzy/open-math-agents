import Dec28XSShort

/-!
Local rigidity of a single centered binary update on three odd entries.
-/
namespace ThreeCubesResearch.XS
namespace Exchange

theorem divisibility {a b : ℤ} (h : a ∣ b) (hb : |b| < a) : b=0 := by
  by_contra hn
  exact (not_le.mpr hb) (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs ..).mpr h))

theorem roots {x y : ℤ} {J : ℕ} (ox : x%2=1) (oy : y%2=1)
    (h : (2:ℤ)^(J+1) ∣ x^2-y^2) :
    (2:ℤ)^J ∣ x-y ∨ (2:ℤ)^J ∣ x+y := by
  by_cases d : 4∣x-y
  · obtain ⟨s,hs⟩ := (show (2:ℤ)∣x+y by omega)
    left
    apply Int.prime_two.pow_dvd_of_dvd_mul_right (b:=s) J (by omega)
    apply (mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp
    rw [← pow_succ',show 2*((x-y)*s)=x^2-y^2 by linear_combination -(x-y)*hs]
    exact h
  · obtain ⟨s,hs⟩ := (show (2:ℤ)∣x-y by omega)
    right
    apply Int.prime_two.pow_dvd_of_dvd_mul_right (b:=s) J (by omega)
    apply (mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp
    rw [← pow_succ',show 2*((x+y)*s)=x^2-y^2 by linear_combination -(x+y)*hs]
    exact h

theorem small_roots {x y X Y : ℤ} {J : ℕ} (ox : x%2=1) (oy : y%2=1)
    (hx : x ≡ X [ZMOD (2:ℤ)^J]) (hy : y ≡ Y [ZMOD (2:ℤ)^J])
    (bx : 2*|X|<2^J) (by' : 2*|Y|<2^J)
    (h : (2:ℤ)^(J+1) ∣ x^2-y^2) :
    X=Y ∨ X= -Y := by
  rcases roots ox oy h with hd|hd
  · left
    exact sub_eq_zero.mp (divisibility ((hx.sub hy).dvd_iff.mp hd)
      ((abs_sub X Y).trans_lt (by omega)))
  · right
    exact eq_neg_of_add_eq_zero_left (divisibility ((hx.add hy).dvd_iff.mp hd)
      ((abs_add_le X Y).trans_lt (by omega)))

theorem odd_sq {x : ℤ} (ox : x%2=1) : x^2 ≡ 1 [ZMOD 4] := by
  obtain ⟨u,hu⟩ : (2:ℤ)∣x-1 := by omega
  exact Int.modEq_iff_dvd.mpr ⟨-u*(u+1),by linear_combination -(x+1+2*u)*hu⟩

theorem weights_zero {a b c x y z : ℤ} {J j : ℕ} (hJ : 2 ≤ J) (hj : J ≤ j)
    (ox : x%2=1) (oy : y%2=1) (oz : z%2=1)
    (ha : |a|≤1) (hb : |b|≤1) (hc : |c|≤1)
    (h : (2:ℤ)^(j+(J+1)) ∣ (x+2^j*a)^3+(y+2^j*b)^3+(z+2^j*c)^3-(x^3+y^3+z^3)) :
    a+b+c=0 := by
  have d := tangent_dvd a b c x y z (x^3+y^3+z^3) hj (by rw [sub_self]; exact dvd_zero _) (by
    rw [show j+1+J = j+(J+1) by omega]
    exact h)
  have d' := Int.prime_two.pow_dvd_of_dvd_mul_left J (by decide : ¬(2:ℤ)∣3) d
  have he := (((odd_sq ox).mul_left a).add ((odd_sq oy).mul_left b)).add ((odd_sq oz).mul_left c)
  simp only [mul_one] at he
  apply divisibility (he.dvd_iff.mp ((pow_dvd_pow (2:ℤ) hJ).trans d'))
  have h1 := abs_add_le a b
  have h2 := abs_add_le (a+b) c
  omega

theorem pair_update {x y a : ℤ} {J j : ℕ} (hj : J ≤ j) (ox : x%2=1) (oy : y%2=1)
    (ha : ¬(2:ℤ)∣a)
    (h : (2:ℤ)^(j+(J+1)) ∣ (x+2^j*a)^3+(y-2^j*a)^3-(x^3+y^3)) :
    (2:ℤ)^(J+1) ∣ x^2-y^2 := by
  have factor : (2:ℤ)^(J+1) ∣ 3*a*(x^2-y^2+2^j*a*(x+y)) := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero j (by decide : (2:ℤ)≠0))).mp
    rw [← pow_add,show 2^j*(3*a*(x^2-y^2+2^j*a*(x+y)))=
      (x+2^j*a)^3+(y-2^j*a)^3-(x^3+y^3) by ring]
    exact h
  have h3 : ¬(2:ℤ)∣3*a :=
    fun e => (Int.prime_two.dvd_mul.mp e).elim (by decide : ¬(2:ℤ)∣3) ha
  have h4 := Int.prime_two.pow_dvd_of_dvd_mul_left (J+1) h3 factor
  have d : (2:ℤ)^(J+1) ∣ 2^j*a*(x+y) := by
    rw [pow_succ]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _) (by omega)
  simpa only [add_sub_cancel_right] using dvd_sub h4 d

theorem support {x y z X Y Z a b c : ℤ} {J j : ℕ} (hJ : 2≤J) (hj : J≤j)
    (ox : x%2=1) (oy : y%2=1) (oz : z%2=1)
    (hx : x ≡ X [ZMOD (2:ℤ)^J]) (hy : y ≡ Y [ZMOD (2:ℤ)^J]) (hz : z ≡ Z [ZMOD (2:ℤ)^J])
    (bx : 2*|X|<2^J) (by' : 2*|Y|<2^J) (bz : 2*|Z|<2^J)
    (nxy : X≠Y) (nxz : X≠Z)
    (ha : |a|≤1) (hb : |b|≤1) (hc : |c|≤1)
    (h : (2:ℤ)^(j+(J+1)) ∣ (x+2^j*a)^3+(y+2^j*b)^3+(z+2^j*c)^3-(x^3+y^3+z^3)) :
    a+b+c=0 ∧ (a=0 ∨ X= -Y ∨ X= -Z) := by
  have s := weights_zero hJ hj ox oy oz ha hb hc h
  refine ⟨s,?_⟩
  by_cases az : a=0
  · exact Or.inl az
  obtain ⟨a₀,a₁⟩ := abs_le.mp ha
  obtain ⟨b₀,b₁⟩ := abs_le.mp hb
  obtain ⟨c₀,c₁⟩ := abs_le.mp hc
  have au : ¬(2:ℤ)∣a := by omega
  obtain ⟨q,hq⟩ := h
  right
  rcases (by omega : (b= -a ∧ c=0) ∨ (b=0 ∧ c= -a)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    apply Or.resolve_left _ nxy
    exact small_roots ox oy hx hy bx by' (pair_update hj ox oy au ⟨q,by linear_combination hq⟩)
  · right
    apply Or.resolve_left _ nxz
    exact small_roots ox oz hx hz bx bz (pair_update hj ox oz au ⟨q,by linear_combination hq⟩)

#print axioms support
end Exchange
end ThreeCubesResearch.XS
