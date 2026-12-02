import SplitLatticeQuadratic

/-! A split integral quadratic of prime leading coefficient has at least one
integer root. This permits directions of cubic sum p times an auxiliary prime. -/

namespace ThreeCubesResearch.SplitLatticePrimeCofactor

open IntegralSecant SplitLatticeQuadratic SumOfThreeCubes

private theorem peel {L b c a d : ℤ} (dn : d≠0) (cop : IsCoprime d a)
    (point : L*a^2+b*a*d+c*d^2=0) :
    ∃ M e : ℤ, L=d*M ∧ ∀ t : ℤ, L*t^2+b*t+c=(d*t-a)*(M*t+e) := by
  have div : d∣L := cop.pow_right.dvd_of_dvd_mul_right (show d∣L*a^2 from
    ⟨-b*a-c*d,by linear_combination point⟩)
  obtain ⟨M,hM⟩ := div
  have e1 : (b+M*a)*a+c*d=0 := by
    apply mul_left_cancel₀ dn;linear_combination point-a^2*hM
  obtain ⟨e,he⟩ : d∣b+M*a := cop.dvd_of_dvd_mul_right ⟨-c,by linear_combination e1⟩
  have ec : c= -a*e := by
    apply mul_left_cancel₀ dn;linear_combination e1-a*he
  exact ⟨M,e,hM,fun t => by linear_combination t^2*hM+t*he+ec⟩

theorem root_of_prime_leading {L b c s : ℤ} (prime : Prime L) (square : s^2=b^2-4*L*c) :
    ∃ k : ℤ, L*k^2+b*k+c=0 := by
  have hg : 0<Int.gcd (-b+s) (2*L) := by
    by_contra! bad
    have h := Int.gcd_dvd_right (-b+s) (2*L)
    rw [show Int.gcd (-b+s) (2*L)=0 by omega] at h
    simp [prime.ne_zero] at h
  obtain ⟨g,a,d,_,cp,ba,ld⟩ := Int.exists_gcd_one' hg
  have dn : d≠0 := by intro h; simp [h,prime.ne_zero] at ld
  have lin : 2*L*a+b*d=s*d := by linear_combination a*ld-d*ba
  have pt : L*a^2+b*a*d+c*d^2=0 := by
    apply mul_left_cancel₀ (show 4*L≠0 from mul_ne_zero (by decide) prime.ne_zero)
    linear_combination (2*L*a+b*d+s*d)*lin+d^2*square
  obtain ⟨M,e,fac,eq⟩ := peel dn (Int.isCoprime_iff_gcd_eq_one.2 cp).symm pt
  rcases prime.irreducible.isUnit_or_isUnit fac with hd|hM
  · rcases Int.isUnit_iff.mp hd with h|h
    · exact ⟨a,by rw [eq,h];ring⟩
    · exact ⟨-a,by rw [eq,h];ring⟩
  · rcases Int.isUnit_iff.mp hM with h|h
    · exact ⟨-e,by rw [eq,h];ring⟩
    · exact ⟨e,by rw [eq,h];ring⟩

theorem integer_parameter {U V : Vector} {n p r L s : ℤ} (pn : p≠0) (cop : IsCoprime p r)
    (prime : Prime L) (lead : total V=p*L) (source : total (onLine U V r p)=n*p^3)
    (square : let X := onLine U V r p
      9*(polar V X)^2-12*total V*polar X V=p^4*s^2) :
    ∃ k : ℤ, total (onLine U V k 1)=n := by
  obtain ⟨b,c,hb,hc,fac⟩ := factor pn cop lead source
  have E := polar_discriminant lead hb hc
  have D := mul_left_cancel₀ (pow_ne_zero _ pn) (square.symm.trans E)
  obtain ⟨k,hk⟩ := root_of_prime_leading prime D
  have f := fac k 1
  exact ⟨k,sub_eq_zero.mp (by simpa [hk] using f)⟩

/-- With a prime residual leading coefficient the square test is exact on
the chosen lattice line. -/
theorem line_iff {U V : Vector} {n p r L : ℤ} (pp : Prime p) (cop : IsCoprime p r)
    (prime : Prime L) (lead : total V=p*L) (source : total (onLine U V r p)=n*p^3) :
    (∃ k : ℤ, total (onLine U V k 1)=n) ↔
    ∃ s : ℤ, let X := onLine U V r p
      9*(polar V X)^2-12*total V*polar X V=p^4*s^2 := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨b,c,hb,hc,fac⟩ := factor pp.ne_zero cop lead source
    have ff := fac k 1
    rw [hk] at ff
    have eq : (p*k-r)*(L*k^2+b*k+c)=0 := by simpa using ff.symm
    have non : p*k-r≠0 := by
      intro e; exact (pp.coprime_iff_not_dvd.1 cop) ⟨k,by linear_combination -e⟩
    have root := (mul_eq_zero.mp eq).resolve_left non
    have dis : b^2-4*L*c=(2*L*k+b)^2 := by linear_combination -4*L*root
    exact ⟨2*L*k+b,by simpa [dis] using polar_discriminant lead hb hc⟩
  · rintro ⟨s,hs⟩
    exact integer_parameter pp.ne_zero cop prime lead source hs

/-- A direction of cubic sum pL with prime L permits one denominator to
remain in the pair of residual roots. The other parameter is integral. -/
theorem cancellation {U V : Vector} {n p r L s : ℤ} (pn : p≠0) (cop : IsCoprime p r)
    (prime : Prime L) (lead : total V=p*L) (source : total (onLine U V r p)=n*p^3)
    (square : let X := onLine U V r p
      9*(polar V X)^2-12*total V*polar X V=p^4*s^2) : IsSumOfThreeCubes n := by
  obtain ⟨k,ee⟩ := integer_parameter pn cop prime lead source square
  exact ⟨onLine U V k 1 0,onLine U V k 1 1,onLine U V k 1 2,ee.symm⟩

theorem cancel_from_residues {n p q r s : ℤ} {X V : Vector} (pp : Prime p) (qp : Prime q)
    (i : Fin 3) (primitive : ¬p∣X i) (point : total X=n*p^3) (lead : total V=p*q)
    (aligned : ∀ j, p∣X j-r*V j)
    (square : 9*(polar V X)^2-12*total V*polar X V=p^4*s^2) : IsSumOfThreeCubes n := by
  let U : Vector := fun j => (X j-r*V j)/p
  have rep : onLine U V r p=X := by
    funext j
    have val := Int.ediv_mul_cancel (aligned j)
    dsimp [onLine,U];linear_combination val
  have cop : IsCoprime p r := pp.coprime_iff_not_dvd.2 (fun d =>
    primitive (by have h := dvd_add (aligned i) (dvd_mul_of_dvd_left d (V i));simpa using h))
  exact cancellation pp.ne_zero cop qp lead (rep ▸ point) (rep ▸ square)

end ThreeCubesResearch.SplitLatticePrimeCofactor
