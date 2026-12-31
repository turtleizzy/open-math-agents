import Dec31ACSystem

/-! A univariate cubic and its derivative give a bounded linear relation, possibly squared. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

structure Root (m : ℕ) (a b c d x : ℤ) : Prop where
  value : (m:ℤ) ∣ a*x^3+b*x^2+c*x+d
  grad : (m:ℤ) ∣ 3*a*x^2+2*b*x+c

theorem Root.linear (e : Root m a b c d x) :
    (m:ℤ) ∣ 9*a*d-b*c-2*(b^2-3*a*c)*x := by
  convert dvd_sub (dvd_mul_of_dvd_right e.value (9*a))
    (dvd_mul_of_dvd_right e.grad (3*a*x+b)) using 1 <;> try rfl
  ring

theorem Root.repeated (e : Root m a b c d x) (z : b^2-3*a*c=0) :
    (m:ℤ) ∣ (b-(-3*a)*x)^2 := by
  convert dvd_mul_of_dvd_right e.grad (3*a) using 1 <;> try rfl
  linear_combination z

theorem cubic_reader (h : Large R n P) (p : Cost R 24 a) (q : Cost R 24 b)
    (r : Cost R 24 c) (s : Cost R 24 d)
    (cover : ∀ m X, Fit n P m X → Root m a b c d (X i))
    (line : a = 0 → b = 0 → c = 0 → d = 0 → False) :
    ∃ u v, v ≠ 0 ∧ Cost R 60 u ∧ Cost R 60 v ∧
      ∀ m X, Fit n P m X → (m:ℤ) ∣ (u-v*X i)^2 := by
  have big := h.big
  have t : Cost R 1 3 := single (by norm_num;omega)
  by_cases z : b^2-3*a*c=0
  · have w : a ≠ 0 := by
      intro g
      have j : b = 0 := by
        rw [g] at z
        nlinarith
      have k : c = 0 := by
        apply h.force r (by decide)
        intro m X f
        simpa only [g,j,mul_zero,zero_mul,zero_add] using (cover m X f).grad
      apply line g j k
      apply h.force s (by decide)
      intro m X f
      simpa only [g,j,k,zero_mul,zero_add] using (cover m X f).value
    have e : Cost R 1 (-3) := single (by norm_num;omega)
    exact ⟨b,-3*a,mul_ne_zero (by decide) w,q.raise h.two (by decide),
      (e.mul p).raise h.two (by decide),fun m X f => (cover m X f).repeated z⟩
  have nine : Cost R 1 9 := single (by norm_num;omega)
  exact ⟨_,_,mul_ne_zero (by decide : (2:ℤ)≠0) z,
    (((nine.mul p).mul s).minus (q.mul r) h.two).raise h.two (by decide),
    ((two_cost h.two).mul ((q.pow 2).minus ((t.mul p).mul r) h.two)).raise h.two (by decide),
    fun m X f => dvd_pow (cover m X f).linear (by decide)⟩

#print axioms cubic_reader

end
end ThreeCubesResearch.AC
