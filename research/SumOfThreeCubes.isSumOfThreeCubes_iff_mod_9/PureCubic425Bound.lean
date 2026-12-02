import PureCubic425
import EvenSplitResidual

/-! A real embedding and an explicit norm-one unit reduce every norm-114
element to a checked box. Even third coefficient is invariant under this unit. -/

namespace ThreeCubesResearch.PureCubic425Bound
open PureCubic425

private def D (a b c : ℝ) := a^2+b^2+c^2-a*b-a*c-b*c

private theorem d_pos (a b c : ℝ) : 0≤D a b c := by
  unfold D; nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

private theorem coordinate {a b c : ℝ} (lo : 1/1000≤a+b+c) (hi : a+b+c<500)
    (eq : (a+b+c)*D a b c=114) : -400≤a ∧ a≤400 := by
  have hd := d_pos a b c
  have cap : D a b c≤114000 := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) hd]
  have S : (3*a-(a+b+c))^2≤(700:ℝ)^2 := by unfold D at cap; nlinarith [sq_nonneg (b-c)]
  have H := abs_le.mp (show |3*a-(a+b+c)|≤700 by simpa using sq_le_sq.mp S)
  constructor <;> linarith

private theorem norm_id {θ η : ℝ} (t : θ^3=425) (s : η^3=1445) (ts : θ*η=85)
    (v : Row) : realVal θ η v * D v.a (v.b*θ) (v.c*η)=(norm v : ℤ) := by
  unfold realVal D PureCubic425.norm
  push_cast
  linear_combination (v.b:ℝ)^3*t+(v.c:ℝ)^3*s-3*(v.a:ℝ)*v.b*v.c*ts

private theorem coordinate_bounds {θ η : ℝ} (θlo : 7<θ) (ηlo : 10<η)
    {v : Row} (t : θ^3=425) (s : η^3=1445) (ts : θ*η=85)
    (n : norm v=114) (lo : 1/1000≤realVal θ η v) (hi : realVal θ η v<500) :
    (-400≤v.a ∧ v.a≤400) ∧ (-60≤v.b ∧ v.b≤60) ∧ (-40≤v.c ∧ v.c≤40) := by
  have E := norm_id t s ts v
  rw [n] at E
  norm_num only [Int.cast_ofNat] at E
  dsimp [realVal] at E lo hi
  have a := coordinate lo hi E
  have b : -400≤(v.b:ℝ)*θ ∧ (v.b:ℝ)*θ≤400 := by
    apply coordinate (b:=(v.a:ℝ)) (c:=v.c*η) (by linarith) (by linarith)
    unfold D at E ⊢;linear_combination E
  have c : -400≤(v.c:ℝ)*η ∧ (v.c:ℝ)*η≤400 := by
    apply coordinate (b:=(v.a:ℝ)) (c:=v.b*θ) (by linarith) (by linarith)
    unfold D at E ⊢;linear_combination E
  have b1 : (-60:ℝ)≤v.b := le_of_mul_le_mul_right (show -60*θ≤(v.b:ℝ)*θ by linarith [b.1]) (by linarith : 0<θ)
  have b2 : (v.b:ℝ)≤60 := le_of_mul_le_mul_right (show (v.b:ℝ)*θ≤60*θ by linarith [b.2]) (by linarith : 0<θ)
  have c1 : (-40:ℝ)≤v.c := le_of_mul_le_mul_right (show -40*η≤(v.c:ℝ)*η by linarith [c.1]) (by linarith : 0<η)
  have c2 : (v.c:ℝ)≤40 := le_of_mul_le_mul_right (show (v.c:ℝ)*η≤40*η by linarith [c.2]) (by linarith : 0<η)
  exact ⟨by exact_mod_cast a,⟨by exact_mod_cast b1,by exact_mod_cast b2⟩,by exact_mod_cast c1,by exact_mod_cast c2⟩

theorem no_even_norm (v : Row) (even : v.c%2=0) : norm v≠114 := by
  intro n
  let θ := (425:ℝ)^((3:ℝ)⁻¹)
  let η := θ^2/5
  have t : θ^3=425 := Real.rpow_inv_natCast_pow (by norm_num) (by decide : (3:ℕ)≠0)
  have tlo : (15:ℝ)/2<θ := (Odd.strictMono_pow (show Odd 3 by decide)).lt_iff_lt.mp (by rw [t];norm_num)
  have thi : θ<(151:ℝ)/20 := (Odd.strictMono_pow (show Odd 3 by decide)).lt_iff_lt.mp (by rw [t];norm_num)
  have h1 : θ^2=5*η := by dsimp [η];ring
  have h2 : θ*η=85 := by dsimp [η];linear_combination t/5
  have h3 : η^2=17*θ := by dsimp [η];linear_combination θ*t/25
  have s : η^3=1445 := by linear_combination η*h3+17*h2
  have ηlo : 10<η := by nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ)≤15/2) tlo]
  have ηhi : η<(23:ℝ)/2 := by
    nlinarith [mul_self_lt_mul_self (by linarith : (0:ℝ)≤θ) thi]
  let U := realVal θ η up
  have Upos : 1<U := by dsimp [U,realVal,up];norm_num;linarith
  have Uhi : U<500000 := by dsimp [U,realVal,up];norm_num;linarith
  have id := norm_id t s h2 v
  rw [n] at id
  have Rpos : 0<realVal θ η v := by
    by_contra! bad
    have h := mul_nonpos_of_nonpos_of_nonneg bad (d_pos (v.a:ℝ) (v.b*θ) (v.c*η))
    norm_num at id;linarith
  obtain ⟨k,hk⟩ := exists_mem_Ico_zpow (show 0<1000*realVal θ η v by positivity) Upos
  obtain ⟨w,nw,ew,atw⟩ := scale h1 h2 h3 v (-k)
  have P : 0<U^k := zpow_pos (by linarith) _
  have H1 := hk.1
  have H2 := hk.2
  rw [zpow_add_one₀ (by linarith : U≠0)] at H2
  have wval : realVal θ η w=realVal θ η v/U^k := by simpa [U,zpow_neg,div_eq_mul_inv,mul_comm] using atw
  have lo : 1/1000≤realVal θ η w := by rw [wval];apply (le_div_iff₀ P).2;linarith
  have hi : realVal θ η w<500 := by
    rw [wval];apply (div_lt_iff₀ P).2
    nlinarith [mul_lt_mul_of_pos_left Uhi P]
  have eq := nw.trans n
  obtain ⟨a,b,c⟩ := coordinate_bounds (by linarith : 7<θ) ηlo t s h2 eq lo hi
  exact box w a b c (ew.trans even) eq

theorem binomial (z u : ℤ) : z^3+425*u^3≠114 := by
  intro h
  apply no_even_norm (⟨z,u,0⟩:Row) (by rfl)
  simpa [PureCubic425.norm] using h

private theorem small : (List.range 457).all (fun m =>
    decide (m≤425) || !JoinedResidualSieve.possible m)=true := by decide +kernel

theorem cofactor_ge_457 {x y z u : ℤ} {m : ℕ} (free : CubeFreeResidual.CubeFree m)
    (rep : x^3+y^3+z^3=114) (thue : z^3+(m:ℤ)*u^3=114) : 457≤m := by
  by_contra! bound
  have H := List.all_eq_true.mp small m (List.mem_range.mpr bound)
  simp [JoinedResidualSieve.necessary rep thue] at H
  have lo := EvenSplitResidual.cofactor_ge_425 free rep thue
  have eq : m=425 := by omega
  subst m
  exact binomial z u thue

end ThreeCubesResearch.PureCubic425Bound
