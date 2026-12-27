import Dec27DicksonBase

/-! Combining two swaps without losing any of the congruences. -/
namespace ThreeCubesResearch.Dickson
open GUCone.Approx
variable {n l m w r p s q t : ℤ}

structure Pair (b : Base n l m w) (r p s q : ℤ) : Prop where
  one : Swap n l m (guard n l m w) b.e r p
  two : Swap n l m (guard n l m w) b.f s q
  cross : IsCoprime (r*p) (s*q)

variable {b : Base n l m w}

theorem Base.pair (b : Base n l m w) {U V W Z : ℝ} (h : U<V) (g : W<Z) :
    ∃ r p s q : ℤ, Pair b r p s q ∧
      (r:ℝ)/p ∈ Set.Ioo U V ∧ (s:ℝ)/q ∈ Set.Ioo W Z := by
  obtain ⟨r,p,h₁,u,v⟩ := b.chart.swap b.modulus b.three b.guards b.units.1 h
  have nd := mul_ne_zero b.guards (mul_ne_zero h₁.non h₁.pos.ne')
  obtain ⟨s,q,h₂,i,j⟩ := b.chart.swap b.modulus b.three nd b.units.2 g
  have hh := h₂.outside.of_mul_left_right
  have e := h₂.outside.of_mul_left_left.mul_left hh.of_mul_left_left
  exact ⟨r,p,s,q,⟨h₁,⟨h₂.pos,h₂.non,e,h₂.internal,h₂.congr,h₂.root,h₂.side⟩,
    hh.of_mul_left_right⟩,⟨u,v⟩,⟨i,j⟩⟩

namespace Pair

theorem data (v : Pair b r p s q) :
    r*s*(p*q)≠0 ∧ IsCoprime (guard n l m w) (r*s*(p*q)) ∧
    IsCoprime (r*s) (p*q) ∧ p*q ≡ b.d*(r*s) [ZMOD m] := by
  have o := v.one.outside.of_mul_left_right
  have g := v.two.outside.of_mul_left_right
  refine ⟨mul_ne_zero (mul_ne_zero v.one.non v.two.non)
    (mul_ne_zero v.one.pos.ne' v.two.pos.ne'),?_,?_,?_⟩
  · rw [show r*s*(p*q)=r*p*(s*q) by ring]
    exact o.mul_right g
  · exact (v.one.internal.mul_right v.cross.of_mul_left_left.of_mul_right_right).mul_left
      (v.cross.of_mul_left_right.of_mul_right_left.symm.mul_right v.two.internal)
  have h := (v.one.congr.mul v.two.congr).mul_left b.d
  rw [show b.d*(b.e*p*(b.f*q))=b.d*b.e*b.f*(p*q) by ring] at h
  exact (h.trans (by simpa using b.seed.unit.mul_right (p*q))).symm

theorem select (v : Pair b r p s q) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ (i:ℤ) ≡ w [ZMOD guard n l m w] ∧
      r*s∣A n l i ∧ p∣B n l i ∧ q∣B n l (-i) := by
  obtain ⟨nz,c,g,_⟩ := v.data
  have rs := v.cross.of_mul_left_left.of_mul_right_left
  have pq := v.cross.of_mul_left_right.of_mul_right_right
  have c₀ : IsCoprime (n*h n l) (r*s) :=
    c.of_mul_right_left.of_mul_left_left.of_mul_left_left.of_mul_left_left.of_mul_left_left
  obtain ⟨u,hu⟩ := (v.one.root.mul v.two.root rs).forA c₀.symm
  obtain ⟨x,hx⟩ := v.one.side
  obtain ⟨y,hy⟩ := v.two.side
  obtain ⟨z,zx,zy⟩ := crt pq x (-y)
  obtain ⟨a,au,az⟩ := crt g u z
  obtain ⟨t,tw,ta⟩ := crt c w a
  obtain ⟨i,hi,et⟩ := high_mod _ (mul_ne_zero b.guards nz) t N
  have ea := (et.of_dvd (dvd_mul_left _ _)).trans ta
  have eu := (ea.of_dvd (dvd_mul_right _ _)).trans au
  have ez := (ea.of_dvd (dvd_mul_left _ _)).trans az
  have ex := (ez.of_dvd (dvd_mul_right _ _)).trans zx
  have ey : -(i:ℤ) ≡ y [ZMOD q] :=
    by simpa using ((ez.of_dvd (dvd_mul_left _ _)).trans zy).neg
  exact ⟨i,hi,(et.of_dvd (dvd_mul_right _ _)).trans tw,(step_A n l eu).dvd_iff.mpr hu,
    (step_B n l ex).dvd_iff.mpr hx,(step_B n l ey).dvd_iff.mpr hy⟩

end Pair
#print axioms Pair.select
end ThreeCubesResearch.Dickson
