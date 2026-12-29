import Dec29RootBarrierCompare

/-! A power-law upper bound forces the scale parameter to be only polynomial in the range of multiples. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh Seven

variable {a b h k E B g S x M r : ℕ} {n D C : ℤ} {A X : Vec}

theorem pay (p : 0< B) (l : 0< g)
    (scale : x*(g*B)^a≤ M^a*(g*S)^b)
    (gain : (↑(g*B:ℕ):ℤ)*g*S≤18*cost A E*sz X)
    (size : sz X^b ≤ C*(↑(g*B*r:ℕ):ℤ)^(a+b)) :
    (x:ℤ)≤(M:ℤ)^a*(18*cost A E)^b*C*(r:ℤ)^(a+b) := by
  let q := g*B
  have qp : 0< q := by unfold q; positivity
  have s : (x:ℤ)*(q:ℤ)^a ≤ (M:ℤ)^a*((g:ℤ)*S)^b := by exact_mod_cast scale
  have d : (q:ℤ)^b*((g:ℤ)*S)^b≤(18*cost A E)^b*sz X^b := by
    rw [←mul_pow,←mul_pow,←mul_assoc]
    exact pow_le_pow_left₀ (by positivity) gain _
  have t : sz X^b≤ C*((q:ℤ)^(a+b)*(r:ℤ)^(a+b)) := by
    rw [←mul_pow,←Nat.cast_mul]
    exact size
  have u := cost_pos A E
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ)<(q:ℤ)^(a+b))
  have v := d.trans (mul_le_mul_of_nonneg_left t (by positivity))
  rw [pow_add] at v ⊢
  linarith [mul_le_mul_of_nonneg_left v (by positivity : 0≤(M:ℤ)^a),
    mul_le_mul_of_nonneg_right s (by positivity : 0≤(q:ℤ)^b)]

theorem paid (rate : Rates a b h k) (p : 0< x) (pm : 0< M)
    (e : B=M*x^(2*(h+k))) (pos : 0< E)
    (w : range E B (x^h) (x^k) g S)
    (gain : (↑(g*B:ℕ):ℤ)*g*S≤18*cost A E*sz X)
    (size : sz X^b ≤ C*(↑(g*B*r:ℕ):ℤ)^(a+b)) :
    (x:ℤ)≤(M:ℤ)^a*(18*cost A E)^b*C*(r:ℤ)^(a+b) := by
  have pg : 0< g := by
    rcases w with ⟨rfl,_⟩|⟨rfl,_⟩|⟨l,_⟩
    · omega
    · omega
    · exact (by positivity : 0< x^k).trans_le l
  exact pay (by rw [e]; positivity) pg (rate.scale p pm e pos w) gain size

#print axioms paid

end ThreeCubesResearch.RootBarrier
