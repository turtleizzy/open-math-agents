import Dec30CBCatalanNumerator

/-! Integer height bounds for large reduced numerators at every nonzero level. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Catalan

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Final

open Pad

def rate : ℤ := 2^65

theorem rate_cast : (rate:ℝ)=price := by norm_num [price,base,rate]

variable {m k n x y z g p q : ℤ}

theorem Chart.height (h : Chart n x y z k m p q g) (i : |z|≤ |y|)
    (d : x+y≠0) (h0 : n≠0) (t : |n| *|k|^3≤ m^3*|y|^3)
    (l : 2*(rate^3*m^12)≤ |k|^3) :
    |k|^3≤8*rate^8*m^27*|n| ∧
    ∃ j : ℕ, (j:ℤ)< m^3*|k|^3*8*|n| *rate^2 ∧
      |y|^3≤ |k|^(3+9*(j+1))*|n| := by
  have e : p≠q := by
    intro a
    apply d
    rw [h.px,h.qy,a]
    ring
  obtain ⟨w,j,u,v⟩ := h.cap i e t (by rw [←rate_cast];exact_mod_cast l)
  rw [←rate_cast] at w u
  have s : q^2≤ |k|^(3*(j+1)) := by exact_mod_cast v
  refine ⟨by exact_mod_cast w,j,by exact_mod_cast u,?_⟩
  apply (h.level_lower h0).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert pow_le_pow_left₀ (sq_nonneg q) s 3 using 1 <;> ring

#print axioms Chart.height

theorem Chart.far (h : Chart n x y z k m p q g) (i : |z|≤ |y|) (d : x+y≠0)
    (t : m^3*|y|^3≤ |n| *|k|^3) : |y|^2≤87*|n| := by
  have b := Int.one_le_abs h.y0
  by_cases s : |n|≤ |y|^3
  · have f : |x|≤2*|y| := by
      rw [h.px,h.qy,abs_mul,abs_mul,abs_neg,abs_of_pos h.qp]
      exact (mul_le_mul_of_nonneg_left (h.short i s) (abs_nonneg g)).trans
        (le_of_eq (by ring))
    have l : |z|^3≤64*|n| := by
      have w := congrArg (fun c : ℤ => |c|^3) h.slope
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos h.mp,abs_pow,mul_pow,mul_pow,mul_pow] at w
      apply le_of_mul_le_mul_left _ (show 0< |k|^3*|y|^3 by
        have := h.k0
        have := h.y0
        positivity)
      rw [mul_assoc,w]
      calc
        _ = m^3*|x|^6 := by ring
        _ ≤ m^3*(2*|y|)^6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) f _) (by
            have := h.mp
            positivity)
        _ = (64*|y|^3)*(m^3*|y|^3) := by ring
        _ ≤ (64*|y|^3)*(|n| *|k|^3) := mul_le_mul_of_nonneg_left t (by positivity)
        _ = _ := by ring
    have a := abs_sub n (z^3)
    rw [show n-z^3=(x+y)*(x^2-x*y+y^2) by linear_combination -h.level,
      abs_mul,abs_pow] at a
    have e := (le_abs_self (x^2-x*y+y^2)).trans
      (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d))
    rw [sq_abs]
    linarith only [sq_nonneg (2*x-y),e,l,a,abs_nonneg n]
  have f := pow_le_pow_right₀ b (by decide : 2≤3)
  linarith only [s,f,abs_nonneg n]

#print axioms Chart.far

/-- Either the pair is small, or both the numerator and height are bounded. -/
theorem cutoff (level : x^3+y^3+z^3=n) (h0 : n≠0)
    (x0 : x≠0) (y0 : y≠0) (z0 : z≠0) (i : |z|≤ |y|) (d : x+y≠0)
    (mp : 0< m) (slope : k*(y*z)=m*x^2) (red : IsCoprime k m)
    (l : 2*(rate^3*m^12)≤ |k|^3) :
    |y|^2≤87*|n| ∨
    |k|^3≤8*rate^8*m^27*|n| ∧
    ∃ j : ℕ, (j:ℤ)< m^3*|k|^3*8*|n| *rate^2 ∧
      |y|^3≤ |k|^(3+9*(j+1))*|n| := by
  obtain ⟨p,q,a,b,c⟩ := fraction (a:= -x) y0
  obtain ⟨g,e⟩ := c.symm.dvd_of_dvd_mul_left (show q∣p*y from ⟨-x,b⟩)
  have k0 := left_ne_zero_of_mul (show k*(y*z)≠0 by rw [slope];positivity)
  have h : Chart n x y z k m p q g := ⟨level,x0,y0,z0,k0,mp,a,slope,red,by
    apply mul_left_cancel₀ a.ne'
    rw [e] at b
    linear_combination b,e.trans (mul_comm _ _),c⟩
  rcases le_total (m^3*|y|^3) (|n| *|k|^3) with t|t
  · exact Or.inl (h.far i d t)
  exact Or.inr (h.height i d h0 t l)

#print axioms cutoff

end Final

section PolyBound

open Pad

variable {K M N Q : ℝ} {j h : ℕ}

/-- Turn the order estimate into a polynomial, for any fixed integer exponent h. -/
theorem power_cut (k : 0<K) (m : 1≤ M)
    (b : K^3*(price^3*M^12)^(h+1)≤(K^3)^(h+1)*(price*M^6))
    (v : (K^3)^j≤ M^3*K^3*8*N*price^2*(price^3*M^12)^j)
    (s : Least K M Q j) :
    Q^2*(price*M^6)≤ K^3*(M^3*K^3*8*N*price^2)^(h+1) := by
  have p := zero_lt_one.trans_le price_one
  have a := zero_lt_one.trans_le m
  have i : K^3/(price*M^6)≤(K^3/(price^3*M^12))^(h+1) := by
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    exact b
  have h1 : (K^3/(price^3*M^12))^j≤ M^3*K^3*8*N*price^2 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact v
  have d := pow_le_pow_left₀ (by positivity) i j
  rw [←pow_mul,mul_comm (h+1),pow_mul] at d
  have f := d.trans (pow_le_pow_left₀ (by positivity) h1 _)
  have g := s.high
  rw [pow_mul K 3,←le_div_iff₀ (by positivity),←div_pow,pow_succ _ j] at g
  apply (le_div_iff₀ (by positivity)).mp
  rw [mul_comm (K^3),mul_div_assoc]
  exact g.trans (mul_le_mul_of_nonneg_right f (by positivity))

variable {m k n x y z g p q : ℤ}

theorem Chart.power_height (c : Chart n x y z k m p q g) (i : |z|≤ |y|)
    (d : x+y≠0) (h0 : n≠0) (t : |n| *|k|^3≤ m^3*|y|^3)
    (l : 2*(rate^3*m^12)≤ |k|^3)
    (b : rate^2*m^6*(rate^3*m^12)^h≤ (|k|^3)^h) :
    |k|^3≤8*rate^8*m^27*|n| ∧
    |y|^3*(rate*m^6)^3≤ |k|^12*|n| *(m^3*|k|^3*8*|n| *rate^2)^(3*(h+1)) := by
  have e : p≠q := by
    intro a
    apply d
    rw [c.px,c.qy,a]
    ring
  have u : 2*(price^3*(m:ℝ)^12)≤ |(k:ℝ)|^3 := by
    rw [←rate_cast];exact_mod_cast l
  have k0 : 0< |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast c.k0)
  have M : (1:ℝ)≤ m := by exact_mod_cast (show 1≤ m by have := c.mp;omega)
  have m0 := c.mp
  obtain ⟨a,g⟩ := threshold k0 M u
  obtain ⟨j,v,s,w⟩ := c.near i (by exact_mod_cast a) g e t
  obtain ⟨f,-⟩ := step_down k0 (zero_lt_one.trans_le M) u v w
  have r0 : 0<rate := by norm_num [rate]
  have z : |k|^3*(rate^3*m^12)^(h+1)≤(|k|^3)^(h+1)*(rate*m^6) := by
    convert mul_le_mul_of_nonneg_left b
      (show 0≤ |k|^3*rate*m^6 by positivity) using 1 <;> first | rfl | ring
  have ql := power_cut k0 M (h:=h) (by rw [←rate_cast];exact_mod_cast z) w s
  rw [←rate_cast] at ql f
  have qr : q^2*(rate*m^6)≤ |k|^3*(m^3*|k|^3*8*|n| *rate^2)^(h+1) :=
    by exact_mod_cast ql
  refine ⟨by exact_mod_cast f,?_⟩
  apply (mul_le_mul_of_nonneg_right (c.level_lower h0) (pow_nonneg
    (show 0≤ rate*m^6 by positivity) 3)).trans
  convert mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) qr 3) (show 0≤ |k|^3*|n| by positivity)
    using 1 <;> ring

#print axioms power_cut
#print axioms Chart.power_height

end PolyBound

end ThreeCubesResearch.Bridge.Catalan
end
