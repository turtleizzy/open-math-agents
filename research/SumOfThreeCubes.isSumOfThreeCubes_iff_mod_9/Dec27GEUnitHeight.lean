import Dec27GEUnitShort

/-! The large-K transfer always gives a triple of height at most the target. -/
namespace ThreeCubesResearch.Dec27GE.Units

variable {a b K m u v w x y z s t : ℤ}

private theorem ge_one {u : ℤ} (h : u≠0) : 1≤|u| := by
  have := abs_pos.mpr h
  omega

theorem gap_prod (ha : 1≤a) (hb : 1≤b) (ht : t≠0)
    (hw : t-a*s≠0) (hv : t+b*s≠0) :
    a*b*|s|^2 ≤ 2*|t| * |t-a*s| * |t+b*s| := by
  have hu : 1≤|t| := ge_one ht
  have hu' : 1≤|t-a*s| := ge_one hw
  have hu'' : 1≤|t+b*s| := ge_one hv
  have hx : a*|s|≤|t|+|t-a*s| := by
    have e := abs_sub t (t-a*s)
    rwa [sub_sub_cancel,abs_mul,abs_of_nonneg (show 0≤a by omega)] at e
  have hy : b*|s|≤|t+b*s|+|t| := by
    have e := abs_sub (t+b*s) t
    rwa [add_sub_cancel_left,abs_mul,abs_of_nonneg (show 0≤b by omega)] at e
  have hz : (a+b)*|s|≤|t+b*s|+|t-a*s| := by
    have e := abs_sub (t+b*s) (t-a*s)
    rwa [show t+b*s-(t-a*s)=(a+b)*s by ring,abs_mul,
      abs_of_nonneg (show 0≤a+b by omega)] at e
  by_cases h : b*|s|≤|t+b*s|
  · have hx' : a*|s|≤2*|t| * |t-a*s| := by nlinarith
    linarith only [mul_le_mul hx' h (by positivity) (by positivity)]
  · have hy' : b*|s|≤2*|t| * |t+b*s| := by nlinarith
    have h' : a*|s|≤|t-a*s| := by linarith
    linarith only [mul_le_mul hy' h' (by positivity) (by positivity)]

theorem norm_bounds (ha : 1≤a) (hb : 1≤b) (hk : 16≤K)
    (ht : t≠0) (hw : t-a*s≠0) (hv : t+b*s≠0)
    (h : 6*|s|≤K*(a+b)) (hn : F a b K s t=m) :
    K*|s|≤6*|m| ∧ K*|t| * |t-a*s| * |t+b*s|≤3*|m| := by
  have h₁ : K*|t| * |t-a*s| * |t+b*s|≤|m|+|s|^3 := by
    have e := abs_sub m (s^3)
    have eq : m-s^3=K*t*(t-a*s)*(t+b*s) := by rw [←hn]; unfold F; ring
    rwa [eq,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg (show 0≤K by omega)] at e
  have h₂ := mul_le_mul_of_nonneg_left (gap_prod ha hb ht hw hv)
    (show 0≤K by omega)
  have ha' : 3*|s|≤K*a*b := by
    linarith only [h,mul_le_mul_of_nonneg_left
      (show a+b≤2*a*b by nlinarith) (show 0≤K by omega)]
  have h₃ := mul_le_mul_of_nonneg_right ha' (sq_nonneg |s|)
  have h₄ : K*|s|≤K*a*b*|s|^2 := by
    have h₄' : |s|≤|s|^2 := by
      by_cases hs : s=0
      · simp [hs]
      · nlinarith [ge_one hs]
    exact mul_le_mul (show K≤K*a*b by nlinarith [show 1≤a*b by nlinarith])
      h₄' (abs_nonneg _) (by positivity)
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem factor_le (hk : 16≤3*u*v*w) (hs : u+v+w=0) : 6*|u|≤3*u*v*w := by
  have hn : v≠0 ∧ w≠0 := by
    constructor <;> intro e <;> subst_vars <;> simp at hk
  have h : 2≤|v| * |w| := by
    have hv : 1≤|v| := ge_one hn.1
    have hw : 1≤|w| := ge_one hn.2
    by_cases h' : 2≤|v| ∨ 2≤|w|
    · rcases h' with h|h <;> nlinarith
    · have hu : |u|≤2 := by
        have h₁ := abs_le.mp (show |v|≤1 by omega)
        have h₂ := abs_le.mp (show |w|≤1 by omega)
        rw [abs_le]; omega
      have eq : |3*u*v*w|=3*|u| * |v| * |w| := by simp only [abs_mul]; norm_num
      rw [show |v|=1 by omega,show |w|=1 by omega,abs_of_nonneg (show 0≤3*u*v*w by omega)] at eq
      omega
  have e : |3*u*v*w|=3*|u| * |v| * |w| := by simp only [abs_mul]; norm_num
  rw [abs_of_nonneg (show 0≤3*u*v*w by omega)] at e
  linarith only [e,mul_le_mul_of_nonneg_left h (abs_nonneg u)]

theorem component (hk : 16≤K) (hu : 6*|u|≤K) (hs : K*|s|≤6*|m|)
    (hX : X≠(0:ℤ)) (hY : Y≠(0:ℤ))
    (ht : K*|t| * |X| * |Y|≤3*|m|) : |s+u*t|≤|m| := by
  have q : K*|t|≤3*|m| := by
    apply le_trans _ ht
    apply le_trans (le_mul_of_one_le_right (by positivity) (ge_one hX))
    exact le_mul_of_one_le_right (by positivity) (ge_one hY)
  have e := abs_add_le s (u*t)
  rw [abs_mul] at e
  linarith only [q,e,hs,mul_le_mul_of_nonneg_right hu (abs_nonneg t),
    mul_le_mul_of_nonneg_right (show 12≤K by omega) (abs_nonneg s)]

theorem small_height (ha : 1≤a) (hb : 1≤b)
    (hk : 16≤3*u*v*w) (hs : u+v+w=0) (hd : v*a-w*b=2)
    (small : 256*|m|≤(3*u*v*w)^2) (hn : N a b (3*u*v*w) x y z=m) :
    ∃ X Y Z : ℤ, X^3+Y^3+Z^3=m ∧ |X|≤|m| ∧ |Y|≤|m| ∧ |Z|≤|m| := by
  by_cases hm : ∃ s : ℤ, s^3=m
  · obtain ⟨s,rfl⟩ := hm
    have h : |s|≤|s^3| := by
      rw [abs_pow]
      by_cases e : s=0
      · simp [e]
      have h₁ : 1≤|s|^2 := by nlinarith [ge_one e]
      rw [pow_succ]
      exact le_mul_of_one_le_left (abs_nonneg _) h₁
    exact ⟨s,0,0,by simp, h,by simp,by simp⟩
  have hm' : m≠0 := fun e => hm ⟨0,by simp [e]⟩
  obtain ⟨s,t,hf,h⟩ := short ha hb hk hm' small hn
  have h₀ : t≠0 ∧ t-a*s≠0 ∧ t+b*s≠0 := by
    unfold F at hf
    refine ⟨?_,?_,?_⟩ <;> intro e <;> apply hm <;> exact ⟨s,by simpa only
      [e,mul_zero,zero_mul,add_zero] using hf⟩
  obtain ⟨ht,hv,hw⟩ := h₀
  obtain ⟨h₁,h₂⟩ := norm_bounds ha hb hk ht hv hw h hf
  have hu := factor_le hk hs
  have hv' := factor_le (show 16≤3*v*w*u by linarith) (show v+w+u=0 by omega)
  have hw' := factor_le (show 16≤3*w*u*v by linarith) (show w+u+v=0 by omega)
  refine ⟨_,_,_,(transfer hs hd s t).trans hf,
    component hk hu h₁ hv hw h₂,?_,?_⟩
  · exact component hk (by linarith only [hv']) h₁ ht hw (by linarith only [h₂])
  · exact component hk (by linarith only [hw']) h₁ ht hv (by linarith only [h₂])

end ThreeCubesResearch.Dec27GE.Units
#print axioms ThreeCubesResearch.Dec27GE.Units.gap_prod
#print axioms ThreeCubesResearch.Dec27GE.Units.norm_bounds
#print axioms ThreeCubesResearch.Dec27GE.Units.factor_le
#print axioms ThreeCubesResearch.Dec27GE.Units.component
#print axioms ThreeCubesResearch.Dec27GE.Units.small_height
