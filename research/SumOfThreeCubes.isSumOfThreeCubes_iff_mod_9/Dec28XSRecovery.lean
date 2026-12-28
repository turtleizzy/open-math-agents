import Dec28XSLine
import Dec28XSPlane
import Dec28XSLimit

/-!
An exact criterion for integer points from coherent dyadic approximations.
A bounded digit in each component and an arbitrary surplus of digits
tending to infinity suffice. No positivity of the level is required.
-/
namespace ThreeCubesResearch.XS

theorem collinear {x y z : ℚ_[2]} {U V W a b c : ℤ}
    (nv : a≠0 ∨ b≠0 ∨ c≠0)
    (p : b*(z-W)=c*(y-V)) (q : c*(x-U)=a*(z-W)) (r : a*(y-V)=b*(x-U)) :
    ∃ t : ℚ_[2], x=U+a*t ∧ y=V+b*t ∧ z=W+c*t := by
  rcases nv with ha|hb|hc
  · have h : (a:ℚ_[2])≠0 := by exact_mod_cast ha
    refine ⟨(x-U)/a,?_,?_,?_⟩
    · rw [mul_div_cancel₀ _ h]; ring
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact r
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact q.symm
  · have h : (b:ℚ_[2])≠0 := by exact_mod_cast hb
    refine ⟨(y-V)/b,?_,?_,?_⟩
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact r.symm
    · rw [mul_div_cancel₀ _ h]; ring
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact p
  · have h : (c:ℚ_[2])≠0 := by exact_mod_cast hc
    refine ⟨(z-W)/c,?_,?_,?_⟩
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact q
    · rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff h, mul_comm]
      exact p.symm
    · rw [mul_div_cancel₀ _ h]; ring

variable (x y z : Digits)
noncomputable def Digits.point (u : Digits) : ℚ_[2] := u.lim

theorem form (A B C : ℤ) (J : ℕ)
    (h : ∀ j ≥ J, A*x.step j+B*y.step j+C*z.step j=0) :
    A*x.point+B*y.point+C*z.point =
    (A:ℚ_[2])*x.val J+(B:ℚ_[2])*y.val J+(C:ℚ_[2])*z.val J := by
  have he := affine x y z (A:ℤ_[2]) B C J (fun j hj => by exact_mod_cast h j hj)
  have eq := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) he
  dsimp [Digits.point]
  push_cast at eq
  exact eq

theorem on_line {a b c : ℤ} (J : ℕ) (nv : a≠0 ∨ b≠0 ∨ c≠0)
    (h : ∀ j ≥ J, b*z.step j-c*y.step j=0 ∧ c*x.step j-a*z.step j=0 ∧
      a*y.step j-b*x.step j=0) :
    ∃ t : ℚ_[2], x.point=x.val J+a*t ∧ y.point=y.val J+b*t ∧ z.point=z.val J+c*t := by
  apply collinear nv
  · have hf := form x y z 0 (-c) b J
      (fun j hj => by linear_combination (h j hj).1)
    push_cast at hf
    linear_combination hf
  · have hf := form x y z c 0 (-a) J
      (fun j hj => by linear_combination (h j hj).2.1)
    push_cast at hf
    linear_combination hf
  · have hf := form x y z (-b) a 0 J
      (fun j hj => by linear_combination (h j hj).2.2)
    push_cast at hf
    linear_combination hf

/-- Exact recovery from coherence and any surplus tending to infinity. -/
theorem recover {n : ℤ} (acc : Accurate x y z n) : Represented n := by
  by_cases hn : n=0
  · exact ⟨0,0,0,by simp [hn]⟩
  have dx : DInt x.point := ⟨x.lim,rfl⟩
  have dy : DInt y.point := ⟨y.lim,rfl⟩
  have dz : DInt z.point := ⟨z.lim,rfl⟩
  have h : x.point^3+y.point^3+z.point^3=n := by
    have eq := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) (value x y z acc)
    dsimp [Digits.point]
    push_cast at eq
    exact eq
  obtain ⟨J,hJ⟩ := tangent x y z acc
  have ht (j : ℕ) (hj : J≤j) :
      x.step j*x.point^2+y.step j*y.point^2+z.step j*z.point^2=0 := by
    have eq := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) (hJ j hj)
    dsimp [Digits.point]
    push_cast at eq
    exact eq
  by_cases active : ∃ i ≥ J, x.step i≠0 ∨ y.step i≠0 ∨ z.step i≠0
  · obtain ⟨i,hi,nv⟩ := active
    by_cases pair : ∃ j ≥ J, y.step i*z.step j-z.step i*y.step j ≠ 0 ∨
        z.step i*x.step j-x.step i*z.step j ≠ 0 ∨
        x.step i*y.step j-y.step i*x.step j ≠ 0
    · obtain ⟨j,hj,indep⟩ := pair
      have e : x.val J*x.point^2+y.val J*y.point^2+z.val J*z.point^2=n := by
        have he := affine x y z (x.lim^2) (y.lim^2) (z.lim^2) J
          (fun k hk => by linear_combination hJ k hk)
        have eq := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) he
        push_cast at eq
        dsimp [Digits.point] at h ⊢
        linear_combination h-eq
      exact plane hn (x.short i) (y.short i) (z.short i) (x.short j) (y.short j) (z.short j)
        indep dx dy dz (ht i hi) (ht j hj) e h
    · push Not at pair
      obtain ⟨t,ex,ey,ez⟩ := on_line x y z J nv pair
      exact line (x.short i) (y.short i) (z.short i) nv dx dy dz ex ey ez (ht i hi) h
  · push Not at active
    have hx := form x y z 1 0 0 J (fun j hj => by simp [(active j hj).1])
    have hy := form x y z 0 1 0 J (fun j hj => by simp [(active j hj).2.1])
    have hz := form x y z 0 0 1 J (fun j hj => by simp [(active j hj).2.2])
    exact recover_all ⟨x.val J,by simpa using hx.symm⟩ ⟨y.val J,by simpa using hy.symm⟩
      ⟨z.val J,by simpa using hz.symm⟩ h

def Fixed (u : ℤ) : Digits where
  val _ := u
  step _ := 0
  short _ := by decide
  next _ := by simp

theorem criterion (n : ℤ) :
    Represented n ↔ ∃ x y z : Digits, Accurate x y z n := by
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨Fixed a,Fixed b,Fixed c,fun _ => ⟨0,fun _ _ => by simp [Fixed,h]⟩⟩
  · rintro ⟨x,y,z,h⟩
    exact recover x y z h

#print axioms recover
#print axioms criterion
end ThreeCubesResearch.XS
