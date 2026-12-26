import Dec26CyclicFactor
import AffineTargetSections

/-! Leading coefficients of the two diagonal cubics in the descent. -/
namespace ThreeCubesResearch.CyclicField
open Polynomial

theorem join_degree (a b : ℚ[X]) :
    (join a b).natDegree=max a.natDegree b.natDegree := by
  have le : (join a b).natDegree ≤ max a.natDegree b.natDegree := by
    change (a.map base+C w*b.map base).natDegree ≤ _
    exact (natDegree_add_le _ _).trans (max_le_max (natDegree_map base).le
      ((natDegree_C_mul_le _ _).trans (natDegree_map base).le))
  refine le_antisymm le (max_le ?_ ?_)
  · by_contra! bad
    have h := coeff_eq_zero_of_natDegree_lt bad
    rw [coeff_join,coeff_natDegree] at h
    have ha : a=0 := leadingCoeff_eq_zero.mp (congrArg QuadraticAlgebra.re h)
    rw [ha,natDegree_zero] at bad
    omega
  · by_contra! bad
    have h := coeff_eq_zero_of_natDegree_lt bad
    rw [coeff_join,coeff_natDegree] at h
    have hb : b=0 := leadingCoeff_eq_zero.mp (congrArg QuadraticAlgebra.im h)
    rw [hb,natDegree_zero] at bad
    omega

theorem join_lc (a b : ℚ[X]) {m : ℕ} (hm : m=max a.natDegree b.natDegree) :
    (join a b).leadingCoeff = base (a.coeff m)+w*base (b.coeff m) := by
  rw [←coeff_natDegree,join_degree,←hm,coeff_join]
  change (⟨a.coeff m,b.coeff m⟩:K)=(⟨a.coeff m,0⟩:K)+(⟨0,1⟩:K)*(⟨b.coeff m,0⟩:K)
  ext <;> simp

theorem degree_pos {f a b d : ℚ[X]} (hf : Prime f) (hd : d ≠ 0)
    (e : a^3+b^3=f*d^3) : 0 < max a.natDegree b.natDegree := by
  have hpos : 0 < f.natDegree := by
    by_contra! bad
    have he := eq_C_of_natDegree_eq_zero (by omega : f.natDegree=0)
    apply hf.not_isUnit
    refine Polynomial.isUnit_iff.mpr ⟨f.coeff 0,?_,he.symm⟩
    exact isUnit_iff_ne_zero.mpr (fun hz => hf.ne_zero (by rw [he,hz,map_zero]))
  have le := natDegree_add_le (a^3) (b^3)
  rw [e,natDegree_mul hf.ne_zero (pow_ne_zero 3 hd),natDegree_pow,natDegree_pow,natDegree_pow] at le
  omega

theorem leading_pair {f a b d : ℚ[X]} {q : ℚ} (lf : f.leadingCoeff=q^3)
    (e : a^3+b^3=f*d^3) {m : ℕ} (hm : m=max a.natDegree b.natDegree) :
    b.coeff m=0 ∨ a.coeff m=0 ∨ b.coeff m= -a.coeff m := by
  by_cases by0 : b.coeff m=0
  · exact Or.inl by0
  by_cases ax0 : a.coeff m=0
  · exact Or.inr (Or.inl ax0)
  refine Or.inr (Or.inr ?_)
  have ax : a.natDegree ≤ m := by omega
  have by' : b.natDegree ≤ m := by omega
  have co : (a^3+b^3).coeff (3*m)=a.coeff m^3+b.coeff m^3 := by
    rw [coeff_add,coeff_pow_of_natDegree_le ax,coeff_pow_of_natDegree_le by']
  by_cases h : a.coeff m^3+b.coeff m^3=0
  · apply (show Odd 3 by decide).pow_injective
    linear_combination h
  have le : (a^3+b^3).natDegree ≤ 3*m := by
    apply (natDegree_add_le _ _).trans
    rw [natDegree_pow,natDegree_pow]
    omega
  have deg := natDegree_eq_of_le_of_coeff_ne_zero le (co.trans_ne h)
  rw [←deg,coeff_natDegree,e,leadingCoeff_mul,leadingCoeff_pow,lf,←mul_pow] at co
  have ne : q*d.leadingCoeff ≠ 0 := by intro hz; rw [hz] at co; norm_num at co; exact h co.symm
  exact False.elim ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) _ _ _
    ax0 by0 ne co.symm)

private theorem no_dual {a b c k : ℚ} (ha : a≠0) (hk : k≠0)
    (sum : a+b+c=0) (prod : a*b*c=k^3) : False := by
  have eq : (2*(b/a)+1)^2=4*(-k/a)^3+1 := by
    field_simp
    linear_combination 4*a*b*sum-4*prod
  have z := AffineTargetSections.plus_curve eq
  exact (div_ne_zero (neg_ne_zero.mpr hk) ha) z

theorem leading_triple {x y z : ℚ[X]} {k : ℚ} (hk : k≠0)
    (sum : x+y+z=0) (prod : x.leadingCoeff*y.leadingCoeff*z.leadingCoeff=k^3) :
    x.leadingCoeff+y.leadingCoeff=0 ∨ x.leadingCoeff+z.leadingCoeff=0 ∨
    y.leadingCoeff+z.leadingCoeff=0 := by
  have nz : x.leadingCoeff*y.leadingCoeff*z.leadingCoeff ≠ 0 := prod.trans_ne (pow_ne_zero _ hk)
  simp only [ne_eq,mul_eq_zero,not_or] at nz
  let m := max (max x.natDegree y.natDegree) z.natDegree
  have hm : m = max (max x.natDegree y.natDegree) z.natDegree := rfl
  have he := congrArg (fun p : ℚ[X] => p.coeff m) sum
  simp only [coeff_add,coeff_zero] at he
  have top (p : ℚ[X]) (hp : p.natDegree ≤ m) :
      (p.natDegree < m ∧ p.coeff m=0) ∨ p.coeff m=p.leadingCoeff := by
    rcases lt_or_eq_of_le hp with h|h
    · exact Or.inl ⟨h,coeff_eq_zero_of_natDegree_lt h⟩
    · exact Or.inr (by rw [←h,coeff_natDegree])
  rcases top x (by omega) with ⟨dx,hx⟩|hx <;>
    rcases top y (by omega) with ⟨dy,hy⟩|hy <;>
    rcases top z (by omega) with ⟨dz,hz⟩|hz <;>
    rw [hx,hy,hz] at he <;> (try simp only [zero_add,add_zero] at he) <;>
    first | omega | exact Or.inl he | exact Or.inr (Or.inl he) | exact Or.inr (Or.inr he)
          | exact False.elim (nz.1.1 he) | exact False.elim (nz.1.2 he)
          | exact False.elim (nz.2 he) | exact False.elim (no_dual nz.1.1 hk he prod)

theorem scale_triple {a b c q k : ℚ} (prod : a*b*c=k^3) (hk : k≠0) (hq : q≠0)
    (opp : a+b=0 ∨ a+q^3*c=0 ∨ b+q^3*c=0) :
    ∃ u v : ℚ, a=c*u^3 ∧ b=c*v^3 := by
  have hc : c≠0 := by intro hz; rw [hz,mul_zero] at prod; exact pow_ne_zero 3 hk prod.symm
  rcases opp with h|h|h
  · have hb : b= -a := by linarith only [h]
    rw [hb] at prod ⊢
    refine ⟨-a/k,a/k,?_,?_⟩ <;> field_simp <;> rw [←prod] <;> ring
  · have ha : a= -(q^3*c) := by linarith only [h]
    rw [ha] at prod ⊢
    refine ⟨-q,-k/(q*c),by ring,?_⟩
    field_simp
    rw [←prod]
    ring
  · have hb : b= -(q^3*c) := by linarith only [h]
    rw [hb] at prod ⊢
    refine ⟨-k/(q*c),-q,?_,by ring⟩
    field_simp
    rw [←prod]
    ring

end ThreeCubesResearch.CyclicField
