import Dec29FXContent

/-! Coefficient gcds for a monic cubic with one specified linear factor. -/

namespace ThreeCubesResearch.FX

private theorem root_scale (d : ℕ) (x a b c : ℤ)
    (eq : x^3 = d*a*x^2 + (d:ℤ)^2*b*x + (d:ℤ)^3*c) : (d:ℤ) ∣ x := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases z : d=0
    · subst d
      simp at eq
      simp [eq]
    by_cases o : d=1
    · simp [o]
    obtain ⟨p,hp,q⟩ := Nat.exists_prime_and_dvd o
    obtain ⟨k,hk⟩ := q
    have sm : k < d := by
      have kp : 0 < k := Nat.pos_of_ne_zero (fun h => z (by rw [hk,h,mul_zero]))
      calc
        k = 1*k := (one_mul _).symm
        _ < p*k := Nat.mul_lt_mul_of_pos_right hp.one_lt kp
        _ = d := hk.symm
    have div : (p:ℤ) ∣ x^3 := by
      rw [eq,hk,Nat.cast_mul]
      exact ⟨(k:ℤ)*a*x^2 + (p:ℤ)*k^2*b*x + (p:ℤ)^2*k^3*c,by ring⟩
    rw [Int.natCast_dvd,Int.natAbs_pow] at div
    obtain ⟨y,rfl⟩ := Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow div)
    rw [hk,Nat.cast_mul] at eq ⊢
    have pp : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e : y^3 = k*a*y^2+(k:ℤ)^2*b*y+(k:ℤ)^3*c := by
      apply mul_left_cancel₀ (pow_ne_zero 3 pp)
      rw [← mul_pow, eq]
      ring
    exact mul_dvd_mul_left _ (ih k sm y e)

private theorem root_dvd {d : ℕ} {x a b c : ℤ}
    (ha : (d:ℤ) ∣ a) (hb : (d:ℤ)^2 ∣ b) (hc : (d:ℤ)^3 ∣ c)
    (eq : x^3 = a*x^2+b*x+c) : (d:ℤ) ∣ x := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨w,rfl⟩ := hc
  exact root_scale d x u v w eq

private theorem sq_product {q x y : ℤ} (u : q ∣ x^2) (v : q ∣ y^2) : q ∣ x*y := by
  apply (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
  rw [mul_pow, pow_two q]
  exact mul_dvd_mul u v

private theorem get_square {q : ℕ} {a t d h : ℤ} (det : a*d=h^3)
    (u : (q:ℤ) ∣ (a+t)^2) (v : (q:ℤ) ∣ a*t+d) (w : (q:ℤ) ∣ h^2) :
    (q:ℤ) ∣ a^2 := by
  have wh : (q:ℤ)^2 ∣ (a+t)*h^3 := by
    apply (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
    rw [mul_pow,show ((q:ℤ)^2)^2=(q:ℤ)*(q:ℤ)^3 by ring,
      show (h^3)^2=(h^2)^3 by ring]
    exact mul_dvd_mul u (pow_dvd_pow_of_dvd w 3)
  have hu : (q:ℤ) ∣ (a+t)^2-2*(a*t+d) := dvd_sub u (dvd_mul_of_dvd_right v _)
  have hv : (q:ℤ)^2 ∣ 2*((a+t)*h^3)-(a*t+d)^2 :=
    dvd_sub (dvd_mul_of_dvd_right wh _) (pow_dvd_pow_of_dvd v 2)
  apply root_dvd hu hv (pow_dvd_pow_of_dvd w 3)
  rw [show (h^2)^3=(h^3)^2 by ring,←det]
  ring

theorem block_content {a t d h : ℤ} (det : a*d=h^3) :
    content ((a+t)^2) (a*t+d) (h^2) = content (a^2) (t^2) d := by
  apply Nat.dvd_antisymm
  · let q := content ((a+t)^2) (a*t+d) (h^2)
    obtain ⟨u,v,w⟩ := dvd_content.mp (dvd_refl q)
    have ha := get_square det u v w
    have ht : (q:ℤ) ∣ t^2 := by
      rw [show t^2=(a+t)^2-2*(a*(a+t))+a^2 by ring]
      exact dvd_add (dvd_sub u (dvd_mul_of_dvd_right (sq_product ha u) _)) ha
    have hd : (q:ℤ) ∣ d := by
      simpa using dvd_sub v (sq_product ha ht)
    exact dvd_content.mpr ⟨ha,ht,hd⟩
  · let q := content (a^2) (t^2) d
    obtain ⟨u,v,w⟩ := dvd_content.mp (dvd_refl q)
    have e := sq_product u v
    have ha : (q:ℤ) ∣ (a+t)^2 := by
      rw [show (a+t)^2=a^2+t^2+2*(a*t) by ring]
      exact dvd_add (dvd_add u v) (dvd_mul_of_dvd_right e _)
    have hh : (q:ℤ) ∣ h^2 := by
      apply (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp
      rw [show (h^2)^3=(h^3)^2 by ring,←det,mul_pow,
        show (q:ℤ)^3=(q:ℤ)*(q:ℤ)^2 by ring]
      exact mul_dvd_mul u (pow_dvd_pow_of_dvd w 2)
    exact dvd_content.mpr ⟨ha,dvd_add e w,hh⟩

theorem block_adj_content {a t d h : ℤ} (det : a*d=h^3) :
    content ((a*t+d)^2) ((a+t)*h^3) (h^4) = content (d^2) ((a*t)^2) (a^2*d) := by
  have dd : d*(a^2*d)=(h^2)^3 := by rw [show (h^2)^3=(h^3)^2 by ring,←det]; ring
  rw [show a*t+d=d+a*t by ring,show (a+t)*h^3=d*(a*t)+a^2*d by rw [←det]; ring,
    show h^4=(h^2)^2 by ring]
  exact block_content dd

#print axioms block_content
#print axioms block_adj_content

end ThreeCubesResearch.FX
