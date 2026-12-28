import Dec28GRPair

/-!
For the full three-cubes problem, the Pell criterion can demand
a direction where both the positive units and all secondary norm
points satisfy the power gap.
-/

namespace ThreeCubesResearch.GRGap
open SumOfThreeCubes

variable {n M a Y R x y z H B q g d u v : ℤ}

structure Sparse (M a Y R : ℤ) : Prop extends GRReduce.Slice M a Y R where
  hm : M≠0
  size : 8*|M|≤3*a
  bad : ¬M∣R

def Box (n : ℤ) : Prop :=
  ∃ x y z : ℤ, n=x^3+y^3+z^3 ∧ |x|≤64*|n| ∧ |y|≤64*|n| ∧ |z|≤64*|n|

def Search (n B q : ℤ) : Prop :=
  Box n ∨ ∃ M a Y R : ℤ, (M=n ∨ M= -n) ∧ Sparse M a Y R ∧ GRReduce.Data M a R B q

theorem Sparse.base (s : Sparse M a Y R) (w : GRReduce.Data M a R B q) :
    ∃ h, Data (3*a) h M R (R-2*M) ∧ ¬M∣3*a*h^2 := by
  obtain ⟨u,v,g,d,hu,hv,_,_,_,_,eq,t⟩ := w
  obtain ⟨k,hk,_⟩ := GRReduce.reduce t (s.toSlice.window hu hv eq)
  have hr : R=3*a*|k|^2+4*M := by rw [sq_abs];omega
  have h₀ : ¬M∣3*a*|k|^2 := by
    intro he
    exact s.bad (by rw [hr];exact dvd_add he (dvd_mul_left _ _))
  have h₁ : k≠0 := by
    intro h
    apply h₀
    simp [h]
  have h₂ := s.hm
  have ha := s.ha
  exact ⟨|k|,⟨by omega,abs_pos.mpr h₁,h₂,hr,by omega,s.size⟩,h₀⟩

theorem Sparse.norm_gap (s : Sparse M a Y R) (w : GRReduce.Data M a R B q)
    (hg : 1<g) (e : R*g^2-3*a*d^2=4*M) (k : ℕ)
    (bound : 16*M^2*scale M k^2≤3*a) :
    (R-2*M)^k<g*scale M k := by
  obtain ⟨h,t,hb⟩ := s.base w
  exact t.gap hb (d:=|d|) ⟨by decide,by omega,abs_nonneg _,by rw [sq_abs];simpa using e⟩
    hg k bound

theorem Sparse.unit_gap (s : Sparse M a Y R) (w : GRReduce.Data M a R B q)
    (hu : 1<u) (hv : 0<v) (e : u^2-3*a*R*v^2=1) (k : ℕ)
    (bound : 16*M^2*scale M k^2≤3*a) :
    (R-2*M)^k<3*u*scale M k := by
  obtain ⟨h,t,hb⟩ := s.base w
  exact t.unit_gap hb hu hv e k bound

private theorem from_orientation (hn : M≠0) (hm : M=n ∨ M= -n) (eq : M=x^3+y^3+z^3)
    (hs : 8*|M|<3*(-(x+y))) (bad : ¬M∣3*((x+y)*(x-y)^2)) (hq : 0<q) :
    Search n B q := by
  let a := -(x+y)
  let R := 4*z^3-a^3
  have ha : 0<a := by unfold a;have := abs_nonneg M;omega
  have hb : 8*|M|<3*a := hs
  have hr : R=3*a*(x-y)^2+4*M := by unfold R a;linear_combination -4*eq
  have hh : x-y≠0 := by intro e;apply bad;simp [e]
  have h₁ : 4*|M|<R := by
    have h₂ : 3*a≤3*a*(x-y)^2 :=
      le_mul_of_one_le_right (by omega) (by have := sq_pos_of_ne_zero hh;omega)
    have h₃ := neg_le_abs M
    omega
  have h₂ : 4*M^2<3*a*R := by
    have h₃ := mul_lt_mul_of_pos_right hb (show 0<R by have := abs_nonneg M;omega)
    have h₄ := mul_le_mul_of_nonneg_left h₁.le (abs_nonneg M)
    nlinarith only [h₃,h₄,sq_abs M,sq_nonneg M]
  have h₃ : ¬M∣R := by
    intro e
    apply bad
    have h₄ := dvd_sub (dvd_mul_left M 4) e
    rwa [show 4*M-R=3*((x+y)*(x-y)^2) by unfold a at hr;linear_combination -hr] at h₄
  have t : Sparse M a z R := ⟨⟨ha,rfl,h₂⟩,hn,hb.le,h₃⟩
  refine Or.inr ⟨M,a,z,R,hm,t,?_⟩
  have hd : GRReduce.disc x y z=3*a*R := by unfold GRReduce.disc R a;ring
  have hns := GRReduce.nonsquare hn eq (by rw [hd];exact h₂)
  rw [hd] at hns
  have hp := t.toSlice.pos
  obtain ⟨u,v,huv,_,hv,hu,_,hvq⟩ :=
    CubicGapPell.large_solution (by positivity : 0<3*a*R) hns hq (max 1 B)
  have hB : B<v := by omega
  have hu₀ : 0<u := by omega
  have p : GRReduce.Point M (3*a) R (3*a*v) 1 (-|x-y|) := by
    constructor
    · rw [neg_sq,sq_abs];linear_combination hr
    · unfold a
      rcases abs_choice (x-y) with e|e <;> rw [e] <;> omega
    · simp
  have p' := (p.move huv (dvd_refl _) t.toSlice.parity).abs_pair
  refine ⟨_,_,_,_,by omega,by omega,by omega,?_,?_,hvq,huv,p'⟩
  · apply lt_of_lt_of_le _ (le_abs_self _)
    have : 0≤3*a*v*|x-y| := by positivity
    rw [mul_neg]
    linarith
  · apply lt_of_lt_of_le _ (neg_le_abs _)
    have h₄ : 0≤u*|x-y| := by positivity
    have h₅ : v≤R*v := le_mul_of_one_le_left hv.le hp
    rw [mul_neg]
    linarith

private theorem from_wide (hn : n≠0) (eq : n=x^3+y^3+z^3) (h : Wide n H x y)
    (hb : 64*|n|<H) (hq : 0<q) : Search n B q := by
  obtain ⟨h₁,h₂⟩ := h
  rcases le_or_gt (x+y) 0 with e|e
  · rw [abs_of_nonpos e] at h₁
    exact from_orientation hn (Or.inl rfl) eq (by have := abs_nonneg n;omega) h₂ hq
  · rw [abs_of_pos e] at h₁
    have t : -n=(-x)^3+(-y)^3+(-z)^3 := by linear_combination -eq
    apply from_orientation (neg_ne_zero.mpr hn) (Or.inr rfl) t _ _ hq
    · rw [abs_neg]
      have := abs_nonneg n
      omega
    · rwa [show 3*((-x+ -y)*(-x- -y)^2)= -(3*((x+y)*(x-y)^2)) by ring,
        neg_dvd,dvd_neg]

theorem Exceptional.box (h : Exceptional n) : Box n := by
  obtain ⟨t,e⟩ := h
  have h₁ : |t|≤|t|^3 := by
    by_cases ht : t=0
    · simp [ht]
    have ht₁ := abs_pos.mpr ht
    simpa using pow_le_pow_right₀ (show 1≤|t| from ht₁) (by decide : 1≤3)
  have hw := abs_nonneg t
  rcases e with e|e
  · subst n
    refine ⟨t,0,0,by ring,?_,by positivity,by positivity⟩
    rw [abs_pow];omega
  · subst n
    refine ⟨t,t,t,by ring,?_,?_,?_⟩ <;>
      rw [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<3)] <;> omega

theorem iff_search (B q : ℤ) (hq : 0<q) :
    IsSumOfThreeCubes n ↔ Search n B q := by
  constructor
  · rintro ⟨x,y,z,eq⟩
    by_cases he : Exceptional n
    · exact Or.inl he.box
    have hn : n≠0 := by intro e;apply he;exact ⟨0,Or.inl (by rw [e];ring)⟩
    let H := max |x| (max |y| |z|)
    have hx : |x|≤H := by unfold H;omega
    have hy : |y|≤H := by unfold H;omega
    have hz : |z|≤H := by unfold H;omega
    have hm : H=|x| ∨ H=|y| ∨ H=|z| := by unfold H;omega
    rcases le_or_gt H (64*|n|) with h|h
    · exact Or.inl ⟨x,y,z,eq,hx.trans h,hy.trans h,hz.trans h⟩
    rcases wide eq hx hy hz hm h he with w|w|w
    · exact from_wide hn eq w h hq
    · exact from_wide (z:=y) hn (by linear_combination eq) w h hq
    · exact from_wide (z:=x) hn (by linear_combination eq) w h hq
  · rintro (⟨x,y,z,eq,_⟩|⟨M,a,Y,R,hm,s,h⟩)
    · exact ⟨x,y,z,eq⟩
    exact GRReduce.Test.sound (B:=B) (q:=q) (Or.inr ⟨M,a,Y,R,hm,s.toSlice,h⟩)

#print axioms Sparse.base
#print axioms Sparse.norm_gap
#print axioms Sparse.unit_gap
#print axioms iff_search

end ThreeCubesResearch.GRGap
