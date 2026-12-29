import Dec29ICNBeatty

/-! Degrees and leading coefficients on the residue line. -/
namespace ThreeCubesResearch.ICN.Part
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {θ : K} {f g : K[X]}
  {d e p q : ℤ}

structure Head (θ : K) (f : K[X]) (d e : ℤ) : Prop where
  nz : f ≠ 0
  deg : (f.natDegree:ℤ) = d
  lead : ∃ c : ℚ, f.leadingCoeff = (c:K)*θ^e

theorem Head.one (θ : K) : Head θ 1 0 0 := ⟨one_ne_zero,by simp,1,by simp⟩

omit [CharZero K] in
theorem Head.X (θ : K) : Head θ X 1 0 := ⟨X_ne_zero,by simp,1,by simp⟩

theorem Head.mul (a : Head θ f d e) (b : Head θ g p q) (t : θ ≠ 0) :
    Head θ (f*g) (d+p) (e+q) := by
  obtain ⟨u,hu⟩ := a.lead
  obtain ⟨v,hv⟩ := b.lead
  exact ⟨mul_ne_zero a.nz b.nz,by rw [natDegree_mul a.nz b.nz,Nat.cast_add,a.deg,b.deg],
    u*v,by rw [leadingCoeff_mul,hu,hv,Rat.cast_mul,zpow_add₀ t];ring⟩

omit [CharZero K] in
theorem Head.sub (a : Head θ f d e) (b : (g.natDegree:ℤ) < d) :
    Head θ (f-g) d e := by
  have hk : g.natDegree < f.natDegree := by have := a.deg; omega
  have hd := natDegree_sub_eq_left_of_natDegree_lt hk
  have h : (f-g).leadingCoeff = f.leadingCoeff := by
    rw [←coeff_natDegree,hd,coeff_sub,coeff_eq_zero_of_natDegree_lt hk,sub_zero,
      coeff_natDegree]
  exact ⟨leadingCoeff_ne_zero.mp (h.symm ▸ leadingCoeff_ne_zero.mpr a.nz),by rw [hd,a.deg],
    by rw [h];exact a.lead⟩

theorem Head.shift (a : Head θ f d e) (t : θ ≠ 0)
    {n : ℚ} (ht : θ^3=(n:K)) (u : e%3=q%3) : Head θ f d q := by
  obtain ⟨c,hc⟩ := a.lead
  let k := e/3 - q/3
  have h : e=3*k+q := by unfold k; omega
  have h3 : θ^(3:ℤ)=(n:K) := by norm_cast
  refine ⟨a.nz,a.deg,c*n^k,?_⟩
  rw [hc,h,zpow_add₀ t,zpow_mul,h3,Rat.cast_mul,Rat.cast_zpow]
  ring

theorem Head.step {a b u : K[X]} {x y : ℤ} {h : K} (t : θ ≠ 0)
    (hxy : 2*y < x) (ha : (a.natDegree:ℤ) ≤ y)
    (hb : Head θ b y (y-x)) (hu : Head θ u (x-y) (-x)) :
    Head θ (b*u-C h*a^2) x (x-(3*x-y)) ∧
    Head θ ((b*u-C h*a^2)*u-C h*a*b^2) (3*x-y-x) (-(3*x-y)) := by
  have g : (a^2).natDegree ≤ 2*a.natDegree := natDegree_pow_le
  have gg := (natDegree_C_mul_le h (a^2)).trans g
  have hv := (hb.mul hu t).sub (g:=C h*a^2) (by omega)
  have h₁ : y+(x-y)=x := by omega
  have h₂ : y-x+(-x)=x-(3*x-y) := by omega
  rw [h₁,h₂] at hv
  have gb : (b^2).natDegree ≤ 2*b.natDegree := natDegree_pow_le
  have ga := natDegree_C_mul_le h a
  have gh : (C h*a*b^2).natDegree ≤ (C h*a).natDegree+(b^2).natDegree := natDegree_mul_le
  have hd := hb.deg
  have hz := (hv.mul hu t).sub (g:=C h*a*b^2) (by omega)
  exact ⟨hv,by convert hz using 1 <;> omega⟩

#print axioms Head.step
#print axioms Head.shift
end ThreeCubesResearch.ICN.Part
