import CommonRadicand

/-! Fixed cubic polynomials controlling a prime shared by two pair cofactors. -/
namespace ThreeCubesResearch.CofactorCollision

/-- If two pair sums are cube roots of four times the target, their equality
determines which of two fixed cubic polynomials has a root. -/
theorem normalized_roots {K : Type*} [Field K] {a b w n : K}
    (sum : (a-w)^3+w^3+(b-w)^3=n) (ha : a^3=4*n) (hb : b^3=4*n)
    (nz : 4*n≠0) :
    (a=b ∧ ∃ t : K, t^3-24*t-46=0) ∨ (a≠b ∧ ∃ t : K, t^3-24*t-26=0) := by
  have an : a≠0 := by rintro rfl; simp [nz.symm] at ha
  by_cases same : a=b
  · subst b
    left
    refine ⟨rfl,2*(w-2*a)/a,?_⟩
    field_simp
    linear_combination -8*sum+2*ha
  · have van : (a-b)*(a^2+a*b+b^2)=0 := by linear_combination ha-hb
    have quad := (mul_eq_zero.mp van).resolve_left (sub_ne_zero.mpr same)
    have sn : a+b≠0 := by
      intro h
      have ne : b= -a := by linear_combination h
      rw [ne] at quad
      have aa : a^2=0 := by linear_combination quad
      exact (pow_ne_zero 2 an) aa
    right
    refine ⟨same,2*(w-(a+b))/(a+b),?_⟩
    field_simp
    linear_combination -8*sum+(21*(a+b)-48*w)*quad+ha+hb

/-- A prime with these three residue conditions can divide at most one of the
three radicands. The conditions are independent of the sizes of the coordinates. -/
theorem private_prime {p : ℕ} [Fact p.Prime] {x y z n : ZMod p}
    (sum : x^3+y^3+z^3=n) (nz : 4*n≠0) (noncube : ∀ t : ZMod p, t^3≠n)
    (root₁ : ∀ t : ZMod p, t^3-24*t-46≠0) (root₂ : ∀ t : ZMod p, t^3-24*t-26≠0) :
    ¬((x+y)*((x+y)^3-4*n)=0 ∧ (y+z)*((y+z)^3-4*n)=0) := by
  have nonzero (u v w : ZMod p) (h : u^3+v^3+w^3=n) : u+v≠0 := by
    intro zero
    have hv : v= -u := by linear_combination zero
    rw [hv] at h
    exact noncube w (by linear_combination h)
  rintro ⟨ha,hb⟩
  have ea := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (nonzero x y z sum))
  have eb := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left
    (nonzero y z x (by linear_combination sum)))
  have h := normalized_roots (a:=x+y) (b:=y+z) (w:=y) (by linear_combination sum) ea eb nz
  rcases h with ⟨_,t,ht⟩|⟨_,t,ht⟩
  · exact root₁ t ht
  · exact root₂ t ht

private instance : Fact (Nat.Prime 151) := ⟨by decide⟩

/-- At 151 the criterion applies to 114, while 456 itself does have cube roots. -/
theorem at_151 {x y z : ℤ} (sum : x^3+y^3+z^3=114) :
    ¬((151:ℤ)∣CommonRadicand.rad 114 (x+y) ∧ (151:ℤ)∣CommonRadicand.rad 114 (y+z)) := by
  have h := congrArg (fun a:ℤ => (a:ZMod 151)) sum
  push_cast at h
  have obs := private_prime h (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rintro ⟨ha,hb⟩
  have e (u v : ℤ) (d : (151:ℤ)∣CommonRadicand.rad 114 (u+v)) :
      ((u:ZMod 151)+v)*(((u:ZMod 151)+v)^3-4*114)=0 := by
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 151).mpr d
    unfold CommonRadicand.rad at zz
    push_cast at zz
    norm_num at zz ⊢
    exact zz
  exact obs ⟨e x y ha,e y z hb⟩

#print axioms normalized_roots
#print axioms private_prime
#print axioms at_151
end ThreeCubesResearch.CofactorCollision
