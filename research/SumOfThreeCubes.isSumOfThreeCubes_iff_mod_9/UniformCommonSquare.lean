import DistinctQuadratic114

/-! A bound on integral points with a common quadratic resolvent for even targets
congruent to three or six modulo nine. -/
namespace ThreeCubesResearch.UniformCommonSquare

open CommonRadicand

private theorem square_gap {s t : ℤ} (hs : 0≤s) (lo : s^2<t^2) (hi : t^2<(s+1)^2) : False := by
  have h := sq_abs t
  by_cases e : |t|≤s
  · nlinarith [mul_nonneg (show 0≤s-|t| by omega) (show 0≤s+|t| by positivity)]
  · nlinarith [mul_nonneg (show 0≤|t|-(s+1) by omega) (show 0≤|t|+(s+1) by positivity)]

private theorem positive_gap {n d t : ℤ} (hn : 0<n) (eq : rad n d=t^2) : |d|≤2*n := by
  unfold rad at eq
  by_contra! h
  rcases abs_choice d with e|e
  · have a : 2*n<d := by omega
    apply square_gap (s:=d^2-1) (t:=t)
    · nlinarith [sq_nonneg (d-1)]
    · nlinarith [mul_nonneg (show 0≤d-2*n-1 by omega) (show 0≤2*d by omega)]
    · nlinarith [mul_pos hn (show 0<d by omega)]
  · have a : d< -2*n := by omega
    apply square_gap (s:=d^2) (t:=t) (sq_nonneg _)
    · nlinarith [mul_pos hn (show 0< -d by omega)]
    · nlinarith [mul_nonneg (show 0≤ -d-2*n-1 by omega) (show 0≤ -2*d by omega)]

/-- The square condition alone puts an explicit height bound on the pair sum. -/
theorem square_pair_bound {n d t : ℤ} (hn : n≠0) (eq : rad n d=t^2) : |d|≤2*|n| := by
  by_cases pos : 0<n
  · simpa [abs_of_pos pos] using positive_gap pos eq
  · have neg : n<0 := by omega
    have eq' : rad (-n) (-d)=t^2 := by unfold rad at *; linear_combination eq
    simpa [abs_neg,abs_of_neg neg] using positive_gap (show 0< -n by omega) eq'

private theorem possibilities (D : ℤ) (h : D.natAbs∣107016)
    (h3 : (D:ZMod 3)=1) (h8 : (D:ZMod 8)=1) : D=1 ∨ D=49 := by
  have nodvd (p : ℕ) (q : ℕ) [NeZero q]
      (hD : (D:ZMod q)=1) (ht : ∀ v:ZMod q, (p:ZMod q)*v≠1) : ¬p∣D.natAbs := by
    intro ht'
    obtain ⟨v,hv⟩ := Int.natCast_dvd.mpr ht'
    have ee := congrArg (fun k:ℤ => (k:ZMod q)) hv
    push_cast at ee
    exact ht v (ee.symm.trans hD)
  have d2 := nodvd 2 8 h8 (by decide)
  have d3 := nodvd 3 3 h3 (by decide)
  have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr d2).symm
  have c3 := (Nat.prime_three.coprime_iff_not_dvd.mpr d3).symm
  have cop : D.natAbs.Coprime (2^3*3) := Nat.coprime_mul_iff_right.mpr ⟨c2.pow_right _,c3⟩
  have div : D.natAbs∣4459 := cop.dvd_of_dvd_mul_left (show D.natAbs∣(2^3*3)*4459 from h)
  exact DistinctQuadratic114.coefficient_cases D div h3 h8

/-- A common integral coefficient at a primitive triple in these congruence
classes is necessarily a square. -/
theorem square_coefficient {n x y z D a b c : ℤ} (target : x^3+y^3+z^3=n)
    (primitive : x.natAbs.gcd (y.natAbs.gcd z.natAbs)=1)
    (even : 2∣n) (mod9 : (n:ZMod 9)=3 ∨ (n:ZMod 9)=6)
    (ea : rad n (x+y)=D*a^2) (eb : rad n (y+z)=D*b^2) (ec : rad n (z+x)=D*c^2) :
    D=1 ∨ D=49 := by
  have dvdD (s t : ℤ) (h : s=D*t^2) : (D.natAbs:ℤ)∣s :=
    Int.natAbs_dvd.mpr ⟨t^2,h⟩
  apply possibilities D (primitive_common_divisor target primitive (dvdD _ _ ea) (dvdD _ _ eb) (dvdD _ _ ec))
  · let red : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3∣9) _
    have lifted := congrArg (fun k:ℤ => (k:ZMod 9)) target
    push_cast at lifted
    have tab : ∀ x y z : ZMod 9, let n:=x^3+y^3+z^3
        (n=3 ∨ n=6) → red (x+y)*(red (x+y)^3-4*red n)=1 := by decide
    have k := tab x y z (lifted ▸ mod9)
    rw [lifted] at k
    simp only [map_add,map_intCast] at k
    have ee := congrArg (fun t:ℤ => (t:ZMod 3)) ea
    unfold rad at ee
    push_cast at ee
    rw [k] at ee
    exact (by decide : ∀ u v:ZMod 3, 1=u*v^2 → u=1) D a ee
  · have lifted := congrArg (fun k:ℤ => (k:ZMod 8)) target
    push_cast at lifted
    have parity : (4:ZMod 8)*n=0 := by
      obtain ⟨k,h⟩ := even
      rw [h]; push_cast; rw [←mul_assoc,show (4:ZMod 8)*2=0 by decide,zero_mul]
    have tab : ∀ x y z : ZMod 8, let n:=x^3+y^3+z^3
        4*n=0 → (x+y)*((x+y)^3-4*n)=1 ∨ (y+z)*((y+z)^3-4*n)=1 ∨
        (z+x)*((z+x)^3-4*n)=1 ∨ (4*x=0 ∧ 4*y=0 ∧ 4*z=0) := by decide
    have k := tab x y z (lifted ▸ parity)
    rw [lifted] at k
    have conv (u v t : ℤ) (h : rad n (u+v)=D*t^2)
        (p : ((u:ZMod 8)+v)*(((u:ZMod 8)+v)^3-4*n)=1) : (D:ZMod 8)=1 := by
      have e := congrArg (fun i:ℤ => (i:ZMod 8)) h
      unfold rad at e
      push_cast at e
      rw [p] at e
      exact (by decide : ∀ u v:ZMod 8, 1=u*v^2 → u=1) D t e
    rcases k with e|e|e|⟨e,f,g⟩
    · exact conv x y a ea e
    · exact conv y z b eb e
    · exact conv z x c ec e
    · have two (r:ℤ) (h : (4:ZMod 8)*r=0) : 2∣r.natAbs := by
        have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*r) 8).mp (by push_cast; exact h)
        apply Int.natCast_dvd.mp
        omega
      have bad := Nat.dvd_gcd (two x e) (Nat.dvd_gcd (two y f) (two z g))
      rw [primitive] at bad
      exact False.elim ((by decide : ¬(2:ℕ)∣1) bad)

theorem coordinate_bound {n x y z D a b c : ℤ} (target : x^3+y^3+z^3=n)
    (primitive : x.natAbs.gcd (y.natAbs.gcd z.natAbs)=1)
    (even : 2∣n) (mod9 : (n:ZMod 9)=3 ∨ (n:ZMod 9)=6)
    (ea : rad n (x+y)=D*a^2) (eb : rad n (y+z)=D*b^2) (ec : rad n (z+x)=D*c^2) :
    |x|≤3*|n| ∧ |y|≤3*|n| ∧ |z|≤3*|n| := by
  have nz : n≠0 := by rintro rfl; revert mod9; decide
  obtain q|q := square_coefficient target primitive even mod9 ea eb ec
  all_goals
    have par (u v : ℤ) (h : rad n u=D*v^2) : |u|≤2*|n| := by
      apply square_pair_bound nz
      first | simpa [q] using h | exact (show rad n u=(7*v)^2 by rw [h,q]; ring)
    have l := par _ _ ea
    have m := par _ _ eb
    have r := par _ _ ec
    rw [abs_le] at l m r
    simp only [abs_le]
    omega

#print axioms square_pair_bound
#print axioms square_coefficient
#print axioms coordinate_bound
end ThreeCubesResearch.UniformCommonSquare
