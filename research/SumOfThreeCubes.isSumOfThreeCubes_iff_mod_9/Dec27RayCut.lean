import Dec27RayBand

/-! All short points on the conic, including the two points present at every level. -/
namespace ThreeCubesResearch.RayConic

variable {n s z q h d t r x : ℤ}

theorem Band.mark (b : Band n s z q h) :
    Circle n s z q 0 2 ∧ Circle n s z q 0 (-2) := by
  unfold Circle
  rw [b.square]
  constructor <;> ring

theorem Band.boundary (b : Band n s z q h) (p : Circle n s z d 0 r)
    (hd : 0 < d) (hq : d ≤ q) : d=q ∧ (r=2 ∨ r= -2) := by
  obtain ⟨hs,_⟩ := b.size
  have hp : 0 < s := by omega
  obtain ⟨u,hu⟩ := b.residue p
  have hh : s ∣ d^2 := by
    refine ⟨-u,?_⟩
    apply mul_left_cancel₀ hp.ne'
    linear_combination -hu
  have hq' := b.square
  have h1 := Int.le_of_dvd (sq_pos_of_pos hd) hh
  have h : d=q := by nlinarith
  subst d
  unfold Circle at p
  have hr : r^2=4 := by
    apply mul_left_cancel₀ (show 3*s^2 ≠ 0 by positivity)
    linear_combination p-12*s*hq'
  exact ⟨rfl,eq_or_eq_neg_of_sq_eq_sq _ _ (by linarith only [hr])⟩

theorem Band.interior (b : Band n s z q h) (p : Circle n s z d t r)
    (hd : 0 < d) (hq : d ≤ q) (ht : t ≠ 0) :
    t=s*d ∧ ∃ x : ℤ, x^3+(s-x)^3+z^3=n ∧ r=d*(2*x-s) := by
  obtain ⟨hs,_⟩ := b.size
  have hp : 0 < s := by omega
  obtain ⟨lo,hi⟩ := b.window p hd hq
  have hh : d^2 ≤ s := by rw [b.square];nlinarith
  have he : t=s*d := by
    have hl : |d*(t-s*d)| < s^2 := by
      rw [abs_mul,abs_of_pos hd]
      have htp : 0<t := by omega
      have hc : |t-s*d| < s*d := abs_lt.mpr (by constructor <;> linarith only [hi,htp])
      linarith only [mul_lt_mul_of_pos_left hc hd,mul_le_mul_of_nonneg_left hh hp.le]
    by_contra hn
    have hz := mul_ne_zero hd.ne' (sub_ne_zero.mpr hn)
    apply hl.not_ge
    apply Int.le_of_dvd (abs_pos.mpr hz)
    simpa only [abs_of_nonneg (sq_nonneg s)] using (abs_dvd_abs ..).mpr (b.residue p)
  have q' : Zero n s z d t (d*h) r := by
    refine ⟨hd,?_,?_⟩
    · linear_combination z^3*he-s*d*b.level
    · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
      unfold Circle at p
      linear_combination p-4*(z^3+3-n)*d*he+4*s*d^2*b.level
  obtain ⟨x,hx,hr,_⟩ := q'.decode hp.ne'
    (by simpa using Int.prime_three.squarefree : Squarefree (3*(1:ℤ)))
    ⟨h,by simpa using b.level⟩ he
  exact ⟨he,x,hx,hr⟩

theorem Band.iff_below (b : Band n s z q h) :
    (∃ x : ℤ, x^3+(s-x)^3+z^3=n) ↔
      ∃ d t r : ℤ, 0<d ∧ d<q ∧ Circle n s z d t r := by
  constructor
  · rintro ⟨x,hx⟩
    have := b.large
    refine ⟨1,s,2*x-s,one_pos,by omega,?_⟩
    unfold Circle
    rw [←hx]
    ring
  rintro ⟨d,t,r,hd,hq,p⟩
  have hn : t ≠ 0 := by
    rintro rfl
    exact hq.ne (b.boundary p hd hq.le).1
  obtain ⟨_,x,hx,_⟩ := b.interior p hd hq.le hn
  exact ⟨x,hx⟩

#print axioms Band.boundary
#print axioms Band.interior
#print axioms Band.iff_below
end ThreeCubesResearch.RayConic
