import SplitLatticePrimeCofactor

/-! An integer secant step that preserves the cubic bounds the size of a
successful direction by a quadratic expression in its height. -/

namespace ThreeCubesResearch.SplitLatticeHeight

open IntegralSecant SplitLatticeQuadratic

/-- A direction of leading coefficient pq with p not dividing q is transverse
at the reduced source on its line. -/
theorem transverse {U V : Vector} {n p q r : ℤ} (hp : Prime p) (cop : IsCoprime p r)
    (pq : ¬p∣q) (lead : total V=p*q) (source : total (onLine U V r p)=n*p^3) :
    polar (onLine U V r p) V≠0 := by
  obtain ⟨b,c,hb,hc,_⟩ := factor hp.ne_zero cop lead source
  have ex : polar (onLine U V r p) V=p^2*polar U V+2*p*r*polar V U+r^2*total V := by
    unfold polar total onLine;ring
  rw [lead] at ex
  intro zero
  have num : q*r^2+b*r*p+c*p^2=0 := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination 3*(zero-ex)+p^2*hc+2*p*r*hb
  exact pq (cop.pow_right.dvd_of_dvd_mul_right
    (show p∣q*r^2 from ⟨-b*r-c*p,by linear_combination num⟩))

/-- Conservation of the cubic along an integer step controls both the step
and the cubic sum of its direction. The step need not be primitive. -/
theorem parameter_bound {X V : Vector} {m : ℤ} (mn : m≠0)
    (conserve : total (onLine X V m 1)=total X) :
    |m|^2*|total V| ≤ 3*|m| * |polar V X|+3*|polar X V| := by
  have product : m*(m^2*total V+3*m*polar V X+3*polar X V)=0 := by
    unfold onLine total at conserve;unfold total polar
    linear_combination conserve
  have e := (mul_eq_zero.mp product).resolve_left mn
  have ee : m^2*total V= -(3*m*polar V X+3*polar X V) := by linarith
  have size : |m^2*total V|≤|3*m*polar V X|+|3*polar X V| := by
    rw [ee,abs_neg];exact abs_add_le _ _
  simpa [abs_mul,abs_pow] using size

/-- Every nonzero integer step returning to its original cubic level
lies in the quadratic-height region. -/
theorem total_bound {X V : Vector} {m : ℤ} (mn : m≠0)
    (conserve : total (onLine X V m 1)=total X) :
    |total V| ≤ 3*|polar V X|+3*|polar X V| := by
  have h := parameter_bound mn conserve
  have hm := abs_pos.mpr mn
  have one : 1≤|m| := by omega
  have a := mul_le_mul_of_nonneg_right one (abs_nonneg (polar X V))
  have b := mul_le_mul_of_nonneg_right one (abs_nonneg (total V))
  have le : |m| * (|m| * |total V|) ≤ |m| * (3*|polar V X|+3*|polar X V|) := by
    linarith
  exact (by simpa using b : |total V| ≤ |m| * |total V|).trans (le_of_mul_le_mul_left le hm)

/-- A successful prime-cofactor line has its cubic sum bounded by the first
and second polar. The bound is quadratic in V for fixed X. -/
theorem polar_bound {U V : Vector} {n p q r s : ℤ} (hp : Prime p) (hq : Prime q)
    (cop : IsCoprime p r) (lead : total V=p*q)
    (source : total (onLine U V r p)=n*p^3)
    (square : let X := onLine U V r p
      9*(polar V X)^2-12*total V*polar X V=p^4*s^2) :
    let X := onLine U V r p
    |total V| ≤ 3*|polar V X|+3*|polar X V| := by
  obtain ⟨k,hk⟩ := SplitLatticePrimeCofactor.integer_parameter hp.ne_zero cop hq lead source square
  have mn : p*k-r≠0 := fun z => (hp.coprime_iff_not_dvd.1 cop) ⟨k,by linarith⟩
  apply total_bound (m:=p*k-r) mn
  have ex : total (onLine (onLine U V r p) V (p*k-r) 1)=p^3*total (onLine U V k 1) := by
    unfold total onLine;ring
  rw [ex,hk,source,mul_comm]

private theorem sum_abs (a b c : ℤ) : |a+b+c|≤|a|+|b|+|c| :=
  (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

/-- The cubic sum of any successful direction is bounded quadratically in
its box height. In particular real sectors separated from the Fermat cubic
cannot supply successful directions of unbounded height. -/
theorem height_bound {U V : Vector} {n p q r s H : ℤ} (hp : Prime p) (hq : Prime q)
    (cop : IsCoprime p r) (lead : total V=p*q)
    (source : total (onLine U V r p)=n*p^3) (height : ∀ i, |V i|≤H)
    (square : let X := onLine U V r p
      9*(polar V X)^2-12*total V*polar X V=p^4*s^2) :
    let X := onLine U V r p
    |total V|≤3*(|X 0|+|X 1|+|X 2|)*H^2+3*((X 0)^2+(X 1)^2+(X 2)^2)*H := by
  let X := onLine U V r p
  have first (i : Fin 3) : |(V i)^2*X i|≤H^2*|X i| := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (height i) _) (abs_nonneg _)
  have second (i : Fin 3) : |(X i)^2*V i|≤(X i)^2*H := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (height i) (sq_nonneg _)
  have f : |polar V X|≤H^2*(|X 0|+|X 1|+|X 2|) := by
    unfold polar
    linarith [sum_abs ((V 0)^2*X 0) ((V 1)^2*X 1) ((V 2)^2*X 2),first 0,first 1,first 2]
  have g : |polar X V|≤((X 0)^2+(X 1)^2+(X 2)^2)*H := by
    unfold polar
    linarith [sum_abs ((X 0)^2*V 0) ((X 1)^2*V 1) ((X 2)^2*V 2),second 0,second 1,second 2]
  have b : |total V|≤3*|polar V X|+3*|polar X V| := polar_bound hp hq cop lead source square
  change |total V|≤3*(|X 0|+|X 1|+|X 2|)*H^2+3*((X 0)^2+(X 1)^2+(X 2)^2)*H
  linarith

end ThreeCubesResearch.SplitLatticeHeight
