import Dec26LineNorm
import Dec26TripleReciprocity

/-! The two nontrivial unit rotations force a different restriction at
three. Integral choices of the two other norm coordinates are allowed. -/
namespace ThreeCubesResearch.CubicLine
open TripleReciprocity

variable {n x y z r u : ℤ} {d T p : ℚ}

private theorem pull_three {s n d p z t u : ℤ}
    (hn : Hard n) (hs : ¬3 ∣ s)
    (he : p^2=s*(n-d^3)) (hc : 3*t^2+4*(n-d^3)*z+d^4+8*n*d=0)
    (ht : p*u=t*(d-z)) : 3 ∣ u := by
  have hn₁ : 3 ∣ n := by unfold Hard at hn; omega
  have hn₂ : ¬9 ∣ n := by unfold Hard at hn; omega
  have hp : ¬3 ∣ p := by
    intro hp
    have hv : 3 ∣ n-d^3 := (Int.prime_three.dvd_mul.mp
      (show 3 ∣ s*(n-d^3) by rw [←he]; exact dvd_pow hp (by decide))).resolve_left hs
    have hd := Int.prime_three.dvd_of_dvd_pow ((dvd_sub_right hn₁).mp hv)
    obtain ⟨a,ha⟩ := hd
    obtain ⟨b,hb⟩ := hp
    have hs9 : 9 ∣ s*n := by
      refine ⟨b^2+3*s*a^3,?_⟩
      rw [ha,hb] at he
      linear_combination -he
    have hcs : IsCoprime ((3:ℤ)^2) s := (Int.prime_three.coprime_iff_not_dvd.mpr hs).pow_left
    exact hn₂ (hcs.dvd_of_dvd_mul_left hs9)
  have hd : ¬3 ∣ d := by
    intro h
    exact hp (Int.prime_three.dvd_of_dvd_pow (show 3 ∣ p^2 by
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_sub hn₁ (dvd_pow h (by decide))) _))
  have hdz : 3 ∣ d-z := by
    have h0 : 3 ∣ d^3*(d-z) := by
      refine ⟨d^3*z-t^2-(n/3)*(4*z+8*d),?_⟩
      have e : n=3*(n/3) := (Int.mul_ediv_cancel' hn₁).symm
      linear_combination hc-(4*z+8*d)*e
    exact (Int.prime_three.dvd_mul.mp h0).resolve_left
      (fun h => hd (Int.prime_three.dvd_of_dvd_pow h))
  apply (Int.prime_three.dvd_mul.mp (show 3 ∣ p*u by
    rw [ht]; exact dvd_mul_of_dvd_right hdz _)).resolve_left hp

theorem Chart.at_three (h : Chart n x y z r u d T p) (hn : Hard n) : 3 ∣ u := by
  obtain ⟨D,W,P,rfl,rfl,rfl⟩ := h.integral
  have hs := (hard_residues hn h.sound).2.1
  apply pull_three (p:=P) (d:=D) (z:=z) (t:=W) hn hs
  · exact_mod_cast h.pair
  · exact_mod_cast h.conic
  · exact_mod_cast h.diff

theorem Chart.rotated (h : Chart n x y z r u d T p)
    (e : u=x ∨ u= -x ∨ u=y ∨ u= -y) : ¬ Hard n := by
  intro hn
  obtain ⟨ha,hb,_⟩ := hard_residues hn h.sound
  have hd := h.at_three hn
  omega

theorem Chart.unit_exclusion (h : Chart n x y z r u d T p)
    (e : r=x+y ∨ r= -(x+y) ∨ u=x ∨ u= -x ∨ u=y ∨ u= -y)
    (hn : Hard n) : 2 ∣ n := by
  rcases e with hr|hr|hu
  · subst r
    exact h.no_odd
  · apply even_target (s:=x+y) (z:=z) (d:=d) (t:=T) h.conic
    rw [h.sextic,hr]
    push_cast
    ring
  · exact (h.rotated hu hn).elim

example : Chart 575 8 (-1) 4 10 (-8) (-10) 60 105 := by
  constructor <;> norm_num

#print axioms Chart.at_three
#print axioms Chart.unit_exclusion
end ThreeCubesResearch.CubicLine
