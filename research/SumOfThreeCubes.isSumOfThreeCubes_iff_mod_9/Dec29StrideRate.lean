import Dec29StridePath

/-! Radices with a prescribed rate of divisibility at a prime, and the derivative congruence. -/
namespace ThreeCubesResearch.Stride

variable {p e J : ℕ}

/-- A rate of precision at one prime. -/
structure Rate (s : Path) (n : ℤ) (p e J : ℕ) : Prop where
  pos : 0 < e
  nz : ∀ j ≥ J, s.q j ≠ 0
  chain : ∀ j ≥ J, s.q j ∣ s.q (j+1)
  power : ∀ j ≥ J, (p:ℤ)^(j/e) ∣ s.q j
  surplus : ∀ j ≥ J, s.q j*(p:ℤ)^(j/e) ∣ cube (s.T j)-n
  width : ∀ j ≥ J, Width (j/e/1000000000000) (s.step j)

variable {s : Path} {n : ℤ} {i j k r : ℕ}

theorem Path.delta (s : Path) {d : ℤ} (l : i≤ j)
    (dv : ∀ t, i ≤ t → t < j → d ∣ s.q t) (a : Fin 3) : d ∣ s.T j a-s.T i a := by
  induction j, l using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [s.next,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_right_comm]
    exact dvd_add (ih (fun t h g => dv _ h (by omega))) (dvd_mul_of_dvd_left (dv j hj (by omega)) _)

theorem Rate.delta (u : Rate s n p e J) (hi : J≤ i) (l : i≤ j)
    (rle : r≤ i/e) (a : Fin 3) : (p:ℤ)^r ∣ s.T j a-s.T i a :=
  s.delta l (fun t it _ => (pow_dvd_pow _ (rle.trans (Nat.div_le_div_right it))).trans
    (u.power t (hi.trans it))) a

theorem Path.change {k : ℤ} (u v w : Vec) (d : ∀ a, k ∣ v a-w a) :
    k ∣ 3*polar u v-3*polar u w := by
  have l (i : Fin 3) : k ∣ u i*v i^2-u i*w i^2 := by
    rw [←mul_sub,sq_sub_sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (d i) _) _
  rw [←mul_sub,show polar u v-polar u w =
    (u 0*v 0^2-u 0*w 0^2)+(u 1*v 1^2-u 1*w 1^2)+(u 2*v 2^2-u 2*w 2^2) by
      unfold polar;ring]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_add (l 0) (l 1)) (l 2)) _

theorem Rate.direct (u : Rate s n p e J) (hi : J≤ i) :
    (p:ℤ)^(i/e) ∣ 3*polar (s.step i) (s.T i) := by
  have g : s.q i*(p:ℤ)^(i/e) ∣ cube (s.T (i+1))-n :=
    (mul_dvd_mul (u.chain _ hi) (pow_dvd_pow _ (Nat.div_le_div_right (Nat.le_succ i)))).trans
      (u.surplus _ (by omega))
  have d := dvd_sub g (u.surplus _ hi)
  rw [s.next,sub_sub_sub_cancel_right] at d
  have id (x : ℤ) (a b : Vec) :
      cube (a+x • b)-cube a = x*(3*polar b a+x*(3*polar a b+x*cube b)) := by
    simp [cube,polar];ring
  rw [id] at d
  exact (dvd_add_left (dvd_mul_of_dvd_left (u.power _ hi) _)).mp
    ((mul_dvd_mul_iff_left (u.nz _ hi)).mp d)

theorem Rate.contact (u : Rate s n p e J) (hi : J≤ i) (l : i≤ j) :
    (p:ℤ)^(i/e) ∣ 3*polar (s.step i) (s.T j) :=
  (dvd_sub_left (u.direct hi)).mp (Path.change _ _ _ (u.delta hi l le_rfl))

#print axioms Rate.direct
#print axioms Rate.contact

end ThreeCubesResearch.Stride
