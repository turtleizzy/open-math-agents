import Dec29FXMeshContact

/-! Compatible families, primitive directions, and local arithmetic. -/
namespace ThreeCubesResearch.MeshSharp

open Stride XS MeshContact

/-- The integer size bound is C^3 |T(q)_i|^3 ≤ q^4 eventually. -/
structure Family (n C : ℤ) (T : ℕ → Vec) : Prop where
  value : ∀ q : ℕ, 0 < q → (q : ℤ)^2 ∣ cube (T q) - n
  compat : ∀ q r : ℕ, 0 < q → 0 < r → q ∣ r → ∀ i, (q : ℤ) ∣ T r i - T q i
  size : ∃ J : ℕ, ∀ q : ℕ, J ≤ q → ∀ i, (C * |T q i|)^3 ≤ (q : ℤ)^4

def AtPrime (T : ℕ → Vec) (p : ℕ) (D : ℤ) (A : Vec) : Prop :=
  ∀ (k : ℕ) (i : Fin 3), (p : ℤ)^k ∣ A i - D*T (p^k) i

def PrimeSet (S : Finset ℕ) (n : ℤ) (M : ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ p ≤ M ∧ ¬ (p : ℤ) ∣ 3*n

def factor (n : ℤ) (M : ℕ) : ℤ := 8 * |n| * (M : ℤ)^12

variable {n C D k g : ℤ} {T : ℕ → Vec} {A X Y U V : Vec}
  {m p q r : ℕ} {i : Fin 3}

theorem nz_of_absent (hn : ¬ Represented n) : n ≠ 0 :=
  fun e => hn ⟨0,0,0,by simp [e]⟩

theorem zero_of_small_dvd {a b : ℤ} (d : a ∣ b) (h : |b| < a) : b = 0 := by
  by_contra ne
  exact h.not_ge (Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs ..).mpr d))

theorem zero_of_all_powers (hp : p.Prime)
    (h : ∀ k : ℕ, (p : ℤ)^k ∣ D) : D = 0 := by
  apply zero_of_small_dvd (h D.natAbs)
  have ht : D.natAbs < p ^ D.natAbs :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  simpa using (show (D.natAbs : ℤ) < (p : ℤ) ^ D.natAbs from by exact_mod_cast ht)

theorem Family.pass (f : Family n C T) (hm : 0 < m) (hq : 0 < q) (hr : 0 < r)
    (u : m ∣ q) (v : m ∣ r) (i : Fin 3) :
    (m : ℤ) ∣ T q i - T r i := by
  simpa using dvd_sub (f.compat m q hm hq u i) (f.compat m r hm hr v i)

theorem AtPrime.lift (a : AtPrime T p D A) (f : Family n C T)
    (hp : p.Prime) (e : ℕ) (hq : 0 < q) (u : p^e ∣ q) (i : Fin 3) :
    (p : ℤ)^e ∣ A i - D*T q i := by
  have z := f.compat _ _ (pow_pos hp.pos e) hq u i
  rw [Nat.cast_pow] at z
  have h := dvd_sub (a e i) (dvd_mul_of_dvd_right z D)
  convert h using 1 <;> try rfl
  ring

theorem cube_congr (h : ∀ i, k ∣ X i - Y i) : k ∣ cube X - cube Y := by
  have u (i : Fin 3) : k ∣ X i ^3 - Y i ^3 := by
    rw [show X i ^3-Y i ^3 = (X i-Y i)*(X i^2+X i*Y i+Y i^2) by ring]
    exact dvd_mul_of_dvd_left (h i) _
  convert dvd_add (dvd_add (u 0) (u 1)) (u 2) using 1 <;> try rfl
  unfold cube
  ring

theorem cube_scale (D : ℤ) (V : Vec) : cube (D • V) = D^3 * cube V := by
  simp only [cube,Pi.smul_apply,smul_eq_mul]
  ring

theorem cube_of_anchor (a : AtPrime T p D A) (f : Family n C T) (hp : p.Prime) :
    cube A = n*D^3 := by
  apply sub_eq_zero.mp
  apply zero_of_all_powers hp
  intro j
  have z : (p : ℤ)^j ∣ cube (T (p^j))-n := by
    have h := f.value (p^j) (pow_pos hp.pos _)
    rw [Nat.cast_pow] at h
    exact (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h
  have c := cube_congr (X := A) (Y := D • T (p^j)) (a j)
  rw [cube_scale] at c
  convert dvd_add c (dvd_mul_of_dvd_right z (D^3)) using 1 <;> try rfl
  ring

theorem primitive (ne : X ≠ 0) :
    ∃ (d : ℤ) (Y U : Vec), 0 < d ∧ X = d • Y ∧ dot U Y = 1 := by
  let a : ℤ := Int.gcd (X 0) (X 1)
  let d : ℤ := Int.gcd a (X 2)
  have dv (i : Fin 3) : d ∣ X i := by
    fin_cases i
    · exact (Int.gcd_dvd_left a (X 2)).trans (Int.gcd_dvd_left (X 0) (X 1))
    · exact (Int.gcd_dvd_left a (X 2)).trans (Int.gcd_dvd_right (X 0) (X 1))
    · exact Int.gcd_dvd_right a (X 2)
  choose Y hY using dv
  have dp : 0 < d := by
    have dn : 0 ≤ d := by unfold d; positivity
    apply lt_of_le_of_ne dn
    intro eq
    apply ne
    ext i
    rw [hY i,←eq,zero_mul]
    rfl
  let U : Vec := ![Int.gcdA (X 0) (X 1)*Int.gcdA a (X 2),
    Int.gcdB (X 0) (X 1)*Int.gcdA a (X 2), Int.gcdB a (X 2)]
  have comb : d = dot U X := by
    change (Int.gcd a (X 2) : ℤ) = _
    rw [Int.gcd_eq_gcd_ab]
    have e := Int.gcd_eq_gcd_ab (X 0) (X 1)
    change a = _ at e
    simp [dot,U]
    linear_combination Int.gcdA a (X 2)*e
  have eq : X = d • Y := funext hY
  refine ⟨d,Y,U,dp,eq,?_⟩
  rw [eq, dot_scale] at comb
  exact mul_left_cancel₀ dp.ne' (comb.symm.trans (mul_one _).symm)

theorem Family.value_down (f : Family n C T) (hq : 0 < q) (u : m ∣ q) :
    (m : ℤ)^2 ∣ cube (T q) - n :=
  (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr u) _).trans (f.value _ hq)

theorem tangent (mk : k ≠ 0) (a : k^2 ∣ cube X - n)
    (b : k^2 ∣ cube Y - n) (e : Y = X + k • V) :
    k ∣ 3 * polar V X := by
  have d := dvd_sub b a
  rw [e,sub_sub_sub_cancel_right] at d
  have eq : cube (X+k • V)-cube X =
      k*(3*polar V X+k*(3*polar X V+k*cube V)) := by
    simp [cube,polar]
    ring
  rw [eq,sq] at d
  exact (dvd_add_left (dvd_mul_right _ _)).mp ((mul_dvd_mul_iff_left mk).mp d)

theorem mk_delta (h : ∀ i, k ∣ Y i-X i) :
    ∃ v : Vec, Y = X + k • v := by
  choose v hv using h
  refine ⟨v,funext fun i => ?_⟩
  exact (sub_eq_iff_eq_add'.mp (hv i))

theorem dot_change (u : ∀ i, k ∣ X i-Y i) (N : Vec) : k ∣ dot X N-dot Y N := by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left (u 0) (N 0))
    (dvd_mul_of_dvd_left (u 1) (N 1))) (dvd_mul_of_dvd_left (u 2) (N 2)) using 1 <;> try rfl
  unfold dot
  ring

theorem polar_change (u : ∀ i, k ∣ A i-D*X i) (V : Vec) :
    k ∣ polar V A-D^2*polar V X := by
  have h (i : Fin 3) : k ∣ V i * A i^2-D^2*(V i*X i^2) := by
    rw [show V i*A i^2-D^2*(V i*X i^2)=(A i-D*X i)*(V i*(A i+D*X i)) by ring]
    exact dvd_mul_of_dvd_left (u i) _
  convert dvd_add (dvd_add (h 0) (h 1)) (h 2) using 1 <;> try rfl
  unfold polar
  ring

theorem dot_bound {a b : ℤ} (s : ∀ i, |X i| ≤ a) (t : ∀ i, |Y i| ≤ b) :
    |dot X Y| ≤ 3*a*b := by
  have bn := (abs_nonneg _).trans (s 0)
  have prod (i : Fin 3) : |X i * Y i| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul (s i) (t i) (abs_nonneg _) bn
  calc
    _ ≤ |X 0 * Y 0 + X 1 * Y 1| + |X 2 * Y 2| := abs_add_le _ _
    _ ≤ |X 0 * Y 0| + |X 1 * Y 1| + |X 2 * Y 2| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ a*b + a*b + a*b := add_le_add (add_le_add (prod 0) (prod 1)) (prod 2)
    _ = _ := by ring

#print axioms cube_of_anchor
#print axioms primitive
#print axioms tangent
#print axioms polar_change

end ThreeCubesResearch.MeshSharp
