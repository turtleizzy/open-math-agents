import Dec30NXWeight

/-! Height estimates for the translated parameters and the pair sum. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace SplitShift.Bounds
variable {n g K B p T σ a v A J : ℤ}

theorem shift (q : Bounds n g K B p T) (hs : σ^2=1)
    (h : SplitShift n g B (σ*p) (-T) a v A J) :
    K^2*B^7 ≤ 6*(g*(-a)) ∧ g*(-a) ≤ 2*(K^2*B^7) ∧
    K^3*B^6 ≤ 2*(g*v) ∧ g*v ≤ 9*(K^3*B^6) := by
  obtain ⟨_,hk,hb,hp,hT⟩ := q.positive
  have pk : 0 < K := by omega
  have a1 := q.grow (a:=1) (b:=1) (c:=2) (d:=7) (by decide) (by decide)
  have p1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) q.tL 2) (by positivity : 0 ≤ B^3)
  have p2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    hT.le q.tU 2) (by positivity : 0 ≤ B^3)
  have v1 := (q.level_bound (a:=3) (b:=0) (by decide)).trans
    (q.mono le_rfl (by decide : 0≤6))
  obtain ⟨u,w⟩ := q.cube
  refine ⟨?_,?_,?_,?_⟩
  · rcases sign_cases hs with rfl|rfl <;>
      linarith only [a1,p1,h.coefficient,q.pU,hp]
  · rcases sign_cases hs with rfl|rfl <;>
      linarith only [a1,p2,h.coefficient,q.pU,hp]
  · linarith only [v1,u,h.level,neg_le_abs n,abs_nonneg n]
  linarith only [v1,w,h.level,le_abs_self n,abs_nonneg n]

theorem bound_c (q : Bounds n g K B p T) (hs : σ^2=1)
    (h : SplitShift n g B (σ*p) (-T) a v A J) :
    K^3*B^8 ≤ 2*(g*c B v) ∧ g*c B v ≤ 9*(K^3*B^8) := by
  obtain ⟨_,_,lv,uv⟩ := q.shift hs h
  have b := sq_nonneg B
  unfold c
  constructor
  · linarith only [mul_le_mul_of_nonneg_right lv b]
  linarith only [mul_le_mul_of_nonneg_right uv b]

/-- A single comparison for both large coordinates. -/
theorem powers (q : Bounds n g K B p T) (hs : σ^2=1)
    (h : SplitShift n g B (σ*p) (-T) a v A J) (i : ℕ) :
    K^(2*i+3)*B^(7*i+6) ≤ (6*(g*(-a)))^i*(2*(g*v)) ∧
    (g*(-a))^i*(g*v) ≤ 2^i*9*(K^(2*i+3)*B^(7*i+6)) := by
  obtain ⟨la,ua,lv,uv⟩ := q.shift hs h
  obtain ⟨_,hk,hb,_⟩ := q.positive
  have pk : 0 < K := by omega
  have pa : 0 < g*(-a) := by linarith only [la,show 0 < K^2*B^7 by positivity]
  have pv : 0 < g*v := by linarith only [lv,show 0 < K^3*B^6 by positivity]
  constructor
  · rw [pow_add,pow_add,pow_mul,pow_mul,show
      (K^2)^i*K^3*((B^7)^i*B^6) = (K^2*B^7)^i*(K^3*B^6) by rw [mul_pow]; ring]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) la _) lv (by positivity) (by positivity)
  rw [pow_add,pow_add,pow_mul,pow_mul,show
      2^i*9*((K^2)^i*K^3*((B^7)^i*B^6)) = (2*(K^2*B^7))^i*(9*(K^3*B^6)) by
        rw [mul_pow,mul_pow]; ring]
  exact mul_le_mul (pow_le_pow_left₀ pa.le ua _) uv pv.le (by positivity)

#print axioms shift
#print axioms bound_c
#print axioms powers
end SplitShift.Bounds

end ThreeCubesResearch.NX
