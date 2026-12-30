import Dec30CBReflectLimit

/-! Almost all levels exclude solutions with yz dividing x squared, including zero coordinates. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Reflect

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Binary

open Filter Topology Finset

variable {h n N : ℕ}

def Binary (h n : ℕ) : Prop := 0<h ∧ ∃ t : ℕ, 4*n=h*(h^2+3*t^2)

theorem binary_zero (h : ℕ) : Tendsto (freq (Binary h)) atTop (𝓝 0) := by
  by_cases i : h=0
  · have f : freq (Binary h)=(fun _ => 0) := by ext N;simp [freq,bin,Binary,i]
    rw [f]
    exact tendsto_const_nhds
  have v : Off (-3) := by
    have r := discr_off (k:=1) (by decide)
    norm_num at r
    exact r
  obtain ⟨q,j,a,u,f⟩ := v.times (Nat.pos_of_ne_zero i)
  refine avoid u ?_
  rintro n ⟨-,t,e⟩ p hp r l
  have : Fact p.Prime := ⟨hp⟩
  apply f p hp r
  have w := congrArg (Nat.cast (R:=ZMod p)) e
  push_cast at w ⊢
  rw [(ZMod.natCast_eq_zero_iff n p).mpr l, mul_zero] at w
  rcases mul_eq_zero.mp w.symm with m|m
  · exact ⟨0,by simp [m]⟩
  exact ⟨3*(t:ZMod p),by linear_combination -3*m⟩

theorem Binary.height {t : ℕ} (i : 0<h) (e : 4*n=h*(h^2+3*t^2)) (j : n≤N) :
    h^2*(t+1)≤8*N := by
  have b : h^3≤4*N := by nlinarith
  have c : h*t^2≤4*N := by nlinarith
  have s : (h^2*t)^2≤(4*N)^2 := by
    convert Nat.mul_le_mul b c using 1 <;> ring
  have f : h^2*t≤4*N := by nlinarith
  have q : h^2≤h^3 := Nat.pow_le_pow_right i (by decide)
  rw [mul_add,mul_one]
  omega

theorem binary_count (h N : ℕ) : (bin (Binary h) N).card * h^2≤8*N := by
  have l (n) (i : n∈bin (Binary h) N) : ∃ t, 4*n=h*(h^2+3*t^2) :=
    (mem_filter.mp i).2.2
  choose! t u using l
  by_cases y : (bin (Binary h) N).Nonempty
  · obtain ⟨n,j,e⟩ := exists_max_image _ t y
    have b : (bin (Binary h) N).card≤ t n+1 := by
      rw [←card_range (t n+1)]
      refine card_le_card_of_injOn t ?_ ?_
      · exact fun _ i => mem_range.mpr (Nat.lt_succ_of_le (e _ i))
      intro a v b w q
      have L := u _ v
      rw [q,←u _ w] at L
      omega
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ b).trans (Binary.height (mem_filter.mp j).2.1
      (u _ j) (mem_Icc.mp (mem_filter.mp j).1).2)
  rw [not_nonempty_iff_eq_empty] at y
  simp [y]

theorem binary_bound (h N : ℕ) : freq (Binary h) N ≤ 8*(h:ℝ)^(-(2:ℝ)) := by
  unfold freq
  rcases h.eq_zero_or_pos with rfl|j
  · have g : bin (Binary 0) N=∅ := by ext n;simp [bin,Binary]
    simp [g]
  rcases N.eq_zero_or_pos with rfl|l
  · rw [Nat.cast_zero,div_zero]
    positivity
  rw [Real.rpow_neg (by positivity),show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    div_le_iff₀ (by positivity),←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast binary_count h N

def Two (n : ℕ) := ∃ y z : ℤ, y^3+z^3=(n:ℤ)

theorem two_zero : Tendsto (freq Two) atTop (𝓝 0) := by
  have L : Tendsto (freq (fun n => ∃ h, Binary h n)) atTop (𝓝 0) :=
    covers ((Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ)< -1)).mul_left 8)
      binary_bound binary_zero (fun _ i => i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L (freq_nonneg Two) ?_
  intro N
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro n i
  obtain ⟨j,y,z,e⟩ := mem_filter.mp i
  have x := (mem_Icc.mp j).1
  have q : y+z≠0 := by
    intro w
    rw [show y= -z by omega] at e
    have : (n:ℤ)=0 := by linear_combination -e
    omega
  refine mem_filter.mpr ⟨j,(y+z).natAbs,Int.natAbs_pos.mpr q,(y-z).natAbs,?_⟩
  have H : 4*(n:ℤ)=(y+z)*((y+z)^2+3*(y-z)^2) := by linear_combination -4*e
  have J := congrArg Int.natAbs H
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul] at J
  rw [show (4:ℤ).natAbs=4 by decide] at J
  rw [J]
  congr 1
  apply Int.ofNat_inj.mp
  rw [Int.natAbs_of_nonneg (by positivity)]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Int.natCast_natAbs,
    Int.natCast_natAbs,sq_abs,sq_abs]
  norm_num

#print axioms two_zero

end Binary

section Exact

open Filter Topology

variable {n : ℕ} {k a b c x y z m : ℤ}

theorem Entry.neg (h : Entry m k a b c) : Entry (-m) k (-a) (-b) (-c) := by
  refine ⟨by linear_combination -h.level,by linear_combination h.conic,?_⟩
  obtain ⟨u,v,w,j⟩ := h.prim
  exact ⟨-u,-v,-w,by linear_combination j⟩

theorem Entry.family (h : Entry m k a b c) (i : k≠0) : Family m.natAbs := by
  unfold Family
  rw [Int.natCast_natAbs]
  rcases le_total 0 m with l|l
  · exact ⟨k,_,_,_,i,by rw [abs_of_nonneg l];exact h⟩
  exact ⟨k,_,_,_,i,by rw [abs_of_nonpos l];exact h.neg⟩

theorem exact_inclusion (i : x≠0) (e : x^3+y^3+z^3=(n:ℤ)) (j : y*z∣x^2) : Cubed n := by
  obtain ⟨k,t⟩ := j
  have hy : y≠0 := by intro l;simp [l] at t;exact i t
  have k0 : k≠0 := by intro l;simp [l] at t;exact i t
  obtain ⟨g,a,b,c,hg,A,B,C,r⟩ := normalize hy x z
  have f : a^2=k*(b*c) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    rw [A,B,C] at t
    linear_combination t
  have R : Entry (a^3+b^3+c^3) k (a^3) (b^3) (c^3) := by
    refine ⟨rfl,?_,r.cube⟩
    rw [←pow_mul,show 3*2=2*3 by decide,pow_mul,f]
    ring
  refine ⟨g.natAbs,_,R.family k0,?_⟩
  have E : (n:ℤ)=g^3*(a^3+b^3+c^3) := by rw [←e,A,B,C];ring
  simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] using congrArg Int.natAbs E

/-- A primitive toric row with integral first entry divided by its cube parameter. -/
def IntegralRow (n : ℕ) :=
  ∃ a b c d : ℤ, Row (n:ℤ) a b c d ∧ Primitive a b c ∧ d≠0 ∧ d∣a

theorem integral_zero : Tendsto (freq IntegralRow) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds family_zero
    (freq_nonneg _) (freq_mono ?_)
  rintro n ⟨a,b,c,d,r,g,v,k,t⟩
  have i : k≠0 := by
    intro h
    rw [h,mul_zero] at t
    have j := r.cube
    rw [t,zero_mul,zero_mul] at j
    exact pow_ne_zero 3 v j.symm
  exact ⟨k,a,b,c,i,of_row r g v (t.trans (mul_comm _ _))⟩

/-- The divisibility test includes every solution with a zero first coordinate. -/
def Divisible (n : ℕ) :=
  ∃ x y z : ℤ, x^3+y^3+z^3=(n:ℤ) ∧ y*z∣x^2

theorem divisible_zero : Tendsto (freq Divisible) atTop (𝓝 0) := by
  refine join_zero two_zero cubed_zero ?_
  rintro n ⟨x,y,z,e,j⟩
  by_cases i : x=0
  · exact Or.inl ⟨y,z,by simpa [i] using e⟩
  exact Or.inr (exact_inclusion i e j)

#print IntegralRow
#print Divisible
#print axioms integral_zero
#print axioms divisible_zero

end Exact

end ThreeCubesResearch.Bridge.Reflect
end
