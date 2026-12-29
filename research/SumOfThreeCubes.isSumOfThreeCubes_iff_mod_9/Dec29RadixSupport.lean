import Dec29RadixTangent

/-! A common affine support for the limits in all completions of one radix. -/
namespace ThreeCubesResearch.Radix

variable {q p : ℕ} [Fact p.Prime] (x y z : Digits q)
variable {K : Type} [Field K] [CharZero K]

/-- Restrictions on a limit that depend on one tail of the integer sequences. -/
structure Support (n : ℤ) (J : ℕ) (X Y Z : K) : Prop where
  value : X^3+Y^3+Z^3=n
  tangent : ∀ i ≥ J, x.step i*X^2+y.step i*Y^2+z.step i*Z^2=0
  plane : x.val J*X^2+y.val J*Y^2+z.val J*Z^2=n
  form : ∀ a b c : ℤ,
    (∀ i ≥ J, a*x.step i+b*y.step i+c*z.step i=0) →
    a*X+b*Y+c*Z = (a:K)*x.val J+(b:K)*y.val J+(c:K)*z.val J

noncomputable def Digits.point (u : Digits q) (hp : p ∣ q) : ℚ_[p] := u.lim hp

theorem tail_support (hp : p ∣ q) (hq : q≠0) {n : ℤ} (acc : Accurate x y z n) :
    ∃ I, ∀ J ≥ I, Support x y z n J (x.point hp) (y.point hp) (z.point hp) := by
  obtain ⟨I,hI⟩ := tangent x y z hp hq acc
  refine ⟨I, fun J hJ => ?_⟩
  have h : (x.point hp)^3+(y.point hp)^3+(z.point hp)^3=n := by
    have eq := congrArg (fun t : ℤ_[p] => (t:ℚ_[p])) (value x y z hp acc)
    dsimp [Digits.point]
    push_cast at eq
    exact eq
  refine ⟨h,?_,?_,?_⟩
  · intro j hj
    have eq := congrArg (fun t : ℤ_[p] => (t:ℚ_[p])) (hI j (hJ.trans hj))
    dsimp [Digits.point]
    push_cast at eq
    exact eq
  · have he := affine x y z hp ((x.lim hp)^2) ((y.lim hp)^2) ((z.lim hp)^2) J
      (fun k hk => by linear_combination hI k (hJ.trans hk))
    have eq := congrArg (fun t : ℤ_[p] => (t:ℚ_[p])) he
    push_cast at eq
    dsimp [Digits.point] at h ⊢
    linear_combination h-eq
  · intro a b c hform
    have he := affine x y z hp (a:ℤ_[p]) b c J (fun j hj => by exact_mod_cast hform j hj)
    have eq := congrArg (fun t : ℤ_[p] => (t:ℚ_[p])) he
    dsimp [Digits.point]
    push_cast at eq
    exact eq

theorem collinear {x y z : K} {U V W a b c : ℤ}
    (nv : a≠0 ∨ b≠0 ∨ c≠0)
    (p : b*(z-W)=c*(y-V)) (q : c*(x-U)=a*(z-W)) (r : a*(y-V)=b*(x-U)) :
    ∃ t : K, x=U+a*t ∧ y=V+b*t ∧ z=W+c*t := by
  rcases nv with ha|hb|hc
  · have h : (a:K)≠0 := by exact_mod_cast ha
    refine ⟨(x-U)/a,?_,?_,?_⟩
    · rw [mul_div_cancel₀ _ h]; ring
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact r
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact q.symm
  · have h : (b:K)≠0 := by exact_mod_cast hb
    refine ⟨(y-V)/b,?_,?_,?_⟩
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact r.symm
    · rw [mul_div_cancel₀ _ h]; ring
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact p
  · have h : (c:K)≠0 := by exact_mod_cast hc
    refine ⟨(z-W)/c,?_,?_,?_⟩
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact q
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact p.symm
    · rw [mul_div_cancel₀ _ h]; ring


variable {x y z} {n : ℤ} {J : ℕ} {X Y Z : K}

theorem Support.line (H : Support x y z n J X Y Z) {a b c : ℤ} (nv : a≠0 ∨ b≠0 ∨ c≠0)
    (h : ∀ j ≥ J, b*z.step j-c*y.step j=0 ∧ c*x.step j-a*z.step j=0 ∧
      a*y.step j-b*x.step j=0) :
    ∃ t : K, X=x.val J+a*t ∧ Y=y.val J+b*t ∧ Z=z.val J+c*t := by
  apply collinear nv
  · have hf := H.form 0 (-c) b
      (fun j hj => by linear_combination (h j hj).1)
    push_cast at hf
    linear_combination hf
  · have hf := H.form c 0 (-a)
      (fun j hj => by linear_combination (h j hj).2.1)
    push_cast at hf
    linear_combination hf
  · have hf := H.form (-b) a 0
      (fun j hj => by linear_combination (h j hj).2.2)
    push_cast at hf
    linear_combination hf


#print axioms tail_support
#print axioms Support.line

end ThreeCubesResearch.Radix
