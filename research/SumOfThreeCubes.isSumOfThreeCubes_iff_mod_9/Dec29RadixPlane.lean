import Dec29RadixSupport

/-! Two independent steps determine each squared coordinate over the rationals. -/
namespace ThreeCubesResearch.Radix

variable {K : Type} [Field K] [CharZero K]

def det (U V W a b c p q r : ℤ) :=
  (b*r-c*q)*U+(c*p-a*r)*V+(a*q-b*p)*W

def normal (U V W a b c p q r n : ℤ) : ℚ :=
  (((b*r-c*q)*n:ℤ):ℚ) / (det U V W a b c p q r:ℚ)

theorem plane_coordinate {n U V W a b c p q r : ℤ} {X Y Z : K} (hn : n≠0)
    (indep : b*r-c*q ≠ 0 ∨ c*p-a*r ≠ 0 ∨ a*q-b*p ≠ 0)
    (ev : a*X^2+b*Y^2+c*Z^2=0) (ew : p*X^2+q*Y^2+r*Z^2=0)
    (e : U*X^2+V*Y^2+W*Z^2=n) :
    (normal U V W a b c p q r n:K)=X^2 := by
  let S := det U V W a b c p q r
  have hx : S*X^2=(((b*r-c*q)*n:ℤ):K) := by
    unfold S det
    push_cast
    linear_combination
      ((b:K)*r-c*q)*e + (q*(W:K)-r*V)*ev + (c*(V:K)-b*W)*ew
  have ns : (S:K)≠0 := by
    intro h
    have hy : S*Y^2=(((c*p-a*r)*n:ℤ):K) := by
      unfold S det
      push_cast
      linear_combination
        ((c:K)*p-a*r)*e + (r*(U:K)-p*W)*ev + (a*(W:K)-c*U)*ew
    have hz : S*Z^2=(((a*q-b*p)*n:ℤ):K) := by
      unfold S det
      push_cast
      linear_combination
        ((a:K)*q-b*p)*e + (p*(V:K)-q*U)*ev + (b*(U:K)-a*V)*ew
    rw [h,zero_mul] at hx hy hz
    rcases indep with i|i|i
    · exact mul_ne_zero i hn (by exact_mod_cast hx.symm)
    · exact mul_ne_zero i hn (by exact_mod_cast hy.symm)
    · exact mul_ne_zero i hn (by exact_mod_cast hz.symm)
  unfold normal
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,div_eq_iff ns,←hx,mul_comm]

#print axioms plane_coordinate

end ThreeCubesResearch.Radix
