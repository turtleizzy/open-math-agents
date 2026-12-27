import Dec27CyExact

/-! Power divisibility for the constant coefficient of a pure cubic norm input. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {n : ℤ} {A B C U V W : Vec ℤ}

structure Once (n : ℤ) : Prop where
  divides : 3∣n
  unit : ¬9∣n

theorem Once.constant (h : Once n) (hd : 3∣N n A) : 3∣A.r := by
  apply Int.prime_three.dvd_of_dvd_pow (n:=3)
  obtain ⟨m,hm⟩ := h.divides
  obtain ⟨p,hp⟩ := hd
  subst n
  unfold N at hp
  exact ⟨p-m*A.s^3-3*m^2*A.t^3+3*m*A.r*A.s*A.t,by linear_combination hp⟩

theorem Once.all (h : Once n) (hd : 27∣N n A) : ∃ B, A=sc 3 B := by
  obtain ⟨a,ha⟩ := h.constant (A:=A) (dvd_trans (show (3:ℤ)∣27 by decide) hd)
  obtain ⟨m,hm⟩ := h.divides
  have un : ¬3∣m := by
    rintro ⟨i,hi⟩
    exact h.unit ⟨i,by rw [hm,hi];ring⟩
  obtain ⟨k,hk⟩ := hd
  unfold N at hk
  rw [ha,hm] at hk
  have s3 : 3∣m*A.s^3 := ⟨3*k-3*a^3-m^2*A.t^3+3*m*a*A.s*A.t,
    by linarith only [hk]⟩
  obtain ⟨b,hb⟩ := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd s3).resolve_left un)
  rw [hb] at hk
  have t3 : 3∣m^2*A.t^3 := ⟨k-a^3-3*m*b^3+3*m*a*b*A.t,by linarith only [hk]⟩
  have m2 : ¬3∣m^2 := fun e => un (Int.prime_three.dvd_of_dvd_pow e)
  obtain ⟨c,hc⟩ := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd t3).resolve_left m2)
  exact ⟨⟨a,b,c⟩,Vec.ext ha hb hc⟩

theorem Once.coeff (h : Once n) (k : ℕ) (d : (3^k)^3∣3*N n A) : 3^k∣A.r := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rcases k with _|j
    · apply h.constant
      obtain ⟨l,hl⟩ := d
      norm_num at hl
      exact ⟨3*l,by linarith only [hl]⟩
    have h27 : 27∣N n A := by
      obtain ⟨l,hl⟩ := d
      rw [pow_succ _ (j+1),pow_succ _ j] at hl
      exact ⟨9*(3^j)^3*l,by linarith only [hl]⟩
    obtain ⟨B,rfl⟩ := h.all h27
    rw [norm_sc,pow_succ _ (j+1),mul_pow] at d
    have e : (3^(j+1))^3 ∣ 3*N n B := by
      obtain ⟨l,hl⟩ := d
      exact ⟨l,by linarith only [hl]⟩
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (ih e)

#print axioms Once.coeff

end
end ThreeCubesResearch.CycleMatrix
