import Dec30IXExtract

/-! The middle term of a binomial expansion after coefficient extraction. -/
namespace ThreeCubesResearch.IX.AS

open Polynomial
noncomputable section
variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

open Finset

omit [Fact p.Prime] in
lemma cast_not_twice (n : ℕ) (hn : 0<n) (hn' : n<2*p) (hne : n≠p) :
    (n:k[X]) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k[X] p]
  rintro ⟨a,rfl⟩
  have ha : a<2 := by
    rw [mul_comm 2] at hn'
    exact lt_of_mul_lt_mul_left hn' (Nat.zero_le _)
  interval_cases a
  · simp at hn
  · simp at hne

lemma off (f g : k[X]) (i j : ℕ) (hij : i+j+2=2*p) (hi : i+1≠p) :
    cut p (wronskian f g*f^i*g^j)=0 := by
  have hn : ((i+1:ℕ):k[X]) ≠ 0 := cast_not_twice p _ (by omega) (by omega) hi
  have h : ((i+1:ℕ):k[X])+((j+1:ℕ):k[X])=0 := by
    rw [← Nat.cast_add, show i+1+(j+1)=2*p by omega,Nat.cast_mul,CharP.cast_eq_zero k[X] p,mul_zero]
  have hd : ((i+1:ℕ):k[X]) * (wronskian f g*f^i*g^j) =
      -derivative (f^(i+1)*g^(j+1)) := by
    rw [derivative_mul,derivative_pow,derivative_pow, Nat.add_sub_cancel,
      Nat.add_sub_cancel, map_natCast, map_natCast, eq_neg_of_add_eq_zero_right h,
      pow_succ, pow_succ, wronskian]
    ring
  apply mul_left_cancel₀ hn
  rw [← cut_natCast_mul,hd,map_neg,cut_derivative,neg_zero,mul_zero]

theorem middle [IsAlgClosed k] (f g : k[X]) :
    cut p (wronskian f g*f^(p-1)*g^(p-1))=X^p*(wronskian f g)^p := by
  have hpow (a : k[X]) : a^p=a^(p-1)*a := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have he : wronskian f g*f^(p-1)*g^(p-1) =
       derivative g*g^(p-1)*f^p - derivative f*f^(p-1)*g^p := by
    rw [wronskian,hpow f,hpow g]
    ring
  rw [he,map_sub,cut_pow,cut_pow,cut_log,cut_log,wronskian,sub_pow_expChar,mul_pow,mul_pow]
  ring

theorem isolate [IsAlgClosed k] (h : ℕ) (hp : p=3*h+1) (f g : k[X]) :
    cut p (wronskian f g * (f^3+g^3)^(2*h)) =
      ((2*h).choose h:k[X])*(X^p*(wronskian f g)^p) := by
  rw [add_pow, mul_sum, map_sum, sum_eq_single_of_mem h (mem_range.mpr (by omega))]
  · rw [mul_comm _ ((2*h).choose h:k[X]),← mul_assoc,mul_comm (wronskian _ _),
        mul_assoc,cut_natCast_mul, ← mul_assoc,← pow_mul, ← pow_mul,
        show 3*(2*h-h)=p-1 by omega, show 3*h=p-1 by omega, middle]
  · intro i him hi
    have hi' := mem_range.mp him
    rw [mul_comm _ ((2*h).choose i:k[X]),← mul_assoc,mul_comm (wronskian _ _),
        mul_assoc,cut_natCast_mul, ← mul_assoc,← pow_mul, ← pow_mul,
        off p f g _ _ (by omega) (by omega),mul_zero]

theorem weight (h : ℕ) (hp : p=3*h+1) : ((2*h).choose h:k[X]) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k[X] p]
  intro hd
  have hf : p ∣ (2*h).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show h≤2*h by omega)]
    exact (hd.mul_right _).mul_right _
  have := (Fact.out : p.Prime).dvd_factorial.mp hf
  omega

#print axioms off
#print axioms middle
#print axioms isolate
#print axioms weight

end

end ThreeCubesResearch.IX.AS
