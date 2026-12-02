import IntegralSecant
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.LinearCombination

/-! A single point of prime denominator on a line through the integer lattice
leaves an integral quadratic factor. Its discriminant can detect cancellation,
including at ordinary points of the cubic at infinity. -/

namespace ThreeCubesResearch.SplitLatticeQuadratic

open IntegralSecant SumOfThreeCubes

def polar (v u : Vector) := v 0^2*u 0+v 1^2*u 1+v 2^2*u 2

private theorem expansion (U V : Vector) (n t d : ℤ) :
    total (onLine U V t d)-n*d^3 = total V*t^3+3*polar V U*t^2*d+
      3*polar U V*t*d^2+(total U-n)*d^3 := by
  unfold total onLine polar;ring

/-- Given reduced parameter r/p and leading coefficient pL, the remaining
quadratic has leading coefficient L. Its other coefficients are uniquely
recovered by two exact divisions. -/
theorem factor {U V : Vector} {n p r L : ℤ} (pn : p≠0) (cop : IsCoprime p r)
    (lead : total V=p*L) (point : total (onLine U V r p)=n*p^3) :
    ∃ b c : ℤ, p*b=3*polar V U+r*L ∧ p*c=3*polar U V+r*b ∧
      ∀ t d : ℤ, total (onLine U V t d)-n*d^3=(p*t-r*d)*(L*t^2+b*t*d+c*d^2) := by
  have ex := expansion U V n r p
  rw [point,sub_self,lead] at ex
  have q : (r*L+3*polar V U)*r^2+3*polar U V*r*p+(total U-n)*p^2=0 := by
    apply mul_left_cancel₀ pn
    linear_combination -ex
  have h : p∣r*L+3*polar V U := cop.pow_right.dvd_of_dvd_mul_right
    (show p∣(r*L+3*polar V U)*r^2 from
      ⟨-3*polar U V*r-(total U-n)*p,by linear_combination q⟩)
  obtain ⟨b,hb⟩ := h
  have qq : (b*r+3*polar U V)*r+(total U-n)*p=0 := by
    apply mul_left_cancel₀ pn
    linear_combination q-r^2*hb
  obtain ⟨c,hc⟩ : p∣b*r+3*polar U V := cop.dvd_of_dvd_mul_right
    ⟨n-total U,by linear_combination qq⟩
  have en : total U-n= -r*c := by
    apply mul_left_cancel₀ pn
    linear_combination qq-r*hc
  refine ⟨b,c,by linear_combination -hb,by linear_combination -hc,?_⟩
  intro t d
  rw [expansion,lead]
  linear_combination t^2*d*hb+t*d^2*hc+d^3*en

/-- An integer square discriminant is an exact decision test for an
integer root of a monic integral quadratic. -/
theorem monic_root_iff (b c : ℤ) : (∃ k : ℤ, k^2+b*k+c=0) ↔ (∃ s : ℤ, s^2=b^2-4*c) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨2*k+b,by linear_combination 4*h⟩
  rintro ⟨s,hs⟩
  have parity (x : ℤ) : x^2%4=(x%2)^2 := by
    obtain ⟨k,hk⟩ : ∃ k : ℤ, x=2*k+x%2 := ⟨x/2,by omega⟩
    have eq : x^2=4*(k^2+k*(x%2))+(x%2)^2 := by linear_combination (x+2*k+x%2)*hk
    have small := Int.emod_nonneg x (by decide : (2:ℤ)≠0)
    have lt := Int.emod_lt_of_pos x (by decide : (0:ℤ)<2)
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] at eq ⊢ <;> norm_num at eq ⊢ <;> omega
  have ep : s^2%4=b^2%4 := by omega
  rw [parity,parity] at ep
  have same : s%2=b%2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ep with h|h <;> omega
  let k := (s-b)/2
  have val : 2*k=s-b := by dsimp [k];omega
  have zero : k^2+b*k+c=0 := by
    have e : 4*(k^2+b*k+c)=0 := by linear_combination (2*k+s+b)*val+hs
    linarith only [e]
  exact ⟨k,zero⟩

/-- For a monic residual quadratic, testing its discriminant square produces
the two integer intersection parameters; the target is a sum of integer cubes. -/
theorem monic_descent {U V : Vector} {n p r : ℤ} (pn : p≠0) (cop : IsCoprime p r)
    (lead : total V=p) (point : total (onLine U V r p)=n*p^3) :
    let b := (3*polar V U+r)/p
    let c := (3*polar U V+r*b)/p
    (∃ s : ℤ, s^2=b^2-4*c) → IsSumOfThreeCubes n := by
  dsimp only
  obtain ⟨b,c,hb,hc,fac⟩ := factor (L:=1) pn cop (by simpa using lead) point
  have bv : (3*polar V U+r)/p=b := by
    rw [show 3*polar V U+r=p*b by linear_combination -hb,Int.mul_ediv_cancel_left _ pn]
  rw [bv,show 3*polar U V+r*b=p*c from hc.symm,Int.mul_ediv_cancel_left _ pn]
  rintro ⟨s,hs⟩
  obtain ⟨k,zero⟩ := (monic_root_iff b c).2 ⟨s,hs⟩
  have f := fac k 1
  simp [zero] at f
  exact ⟨onLine U V k 1 0,onLine U V k 1 1,onLine U V k 1 2,by
    change n=total (onLine U V k 1); linarith only [f]⟩

/-- At a rational double root of the remaining quadratic, the reduced
denominator squared divides its leading coefficient. -/
theorem repeated_denominator {L b c a d : ℤ} (cop : IsCoprime d a)
    (point : L*a^2+b*a*d+c*d^2=0) (tangent : 2*L*a+b*d=0) : d^2∣L := by
  exact (cop.pow_left.pow_right).dvd_of_dvd_mul_right
    (show d^2∣L*a^2 from ⟨c,by linear_combination a*tangent-point⟩)

/-- With square-free L, any rational double root of the remaining quadratic
already gives an integer triple. -/
theorem repeated_descent {U V : Vector} {n p r L b c a d : ℤ}
    (fac : ∀ t w : ℤ, total (onLine U V t w)-n*w^3=
      (p*t-r*w)*(L*t^2+b*t*w+c*w^2)) (free : Squarefree L) (cop : IsCoprime d a)
    (point : L*a^2+b*a*d+c*d^2=0) (tangent : 2*L*a+b*d=0) : IsSumOfThreeCubes n := by
  have dv := repeated_denominator cop point tangent
  have du : IsUnit d := free d (by simpa [pow_two] using dv)
  have f := fac a d
  rw [point,mul_zero] at f
  rcases Int.isUnit_iff.mp du with h|h
  · subst d
    exact ⟨onLine U V a 1 0,onLine U V a 1 1,onLine U V a 1 2,by
      change n=total (onLine U V a 1);simpa using (sub_eq_zero.mp f).symm⟩
  · subst d
    refine ⟨-onLine U V a (-1) 0,-onLine U V a (-1) 1,-onLine U V a (-1) 2,?_⟩
    unfold total at f
    linear_combination f

/-- Read the residual discriminant directly from the given numerator X.
It is independent of the chosen lattice anchor. -/
theorem polar_discriminant {U V : Vector} {p r L b c : ℤ} (lead : total V=p*L)
    (hb : p*b=3*polar V U+r*L) (hc : p*c=3*polar U V+r*b) :
    let X := onLine U V r p
    9*(polar V X)^2-12*total V*polar X V=p^4*(b^2-4*L*c) := by
  dsimp only
  have e1 : polar V (onLine U V r p)=p*polar V U+r*total V := by
    unfold polar total onLine;ring
  have e2 : polar (onLine U V r p) V=p^2*polar U V+2*p*r*polar V U+r^2*total V := by
    unfold polar total onLine;ring
  rw [e1,e2,lead]
  linear_combination -p^2*(p*b+3*polar V U-3*r*L)*hb+4*p^3*L*hc

/-- The numerator-only square test on a line of cubic leading coefficient p. -/
theorem polar_square_descent {U V : Vector} {n p r s : ℤ} (pn : p≠0) (cop : IsCoprime p r)
    (lead : total V=p) (point : total (onLine U V r p)=n*p^3)
    (square : let X := onLine U V r p
      9*(polar V X)^2-12*p*polar X V=p^4*s^2) : IsSumOfThreeCubes n := by
  obtain ⟨b,c,hb,hc,_⟩ := factor (L:=1) pn cop (by simpa using lead) point
  have E := polar_discriminant (L:=1) (by simpa using lead) hb hc
  rw [lead] at E
  have dis : s^2=b^2-4*1*c := mul_left_cancel₀ (pow_ne_zero _ pn) (square.symm.trans E)
  apply monic_descent pn cop lead point
  rw [show 3*polar V U+r=p*b by linear_combination -hb,Int.mul_ediv_cancel_left _ pn,
      show 3*polar U V+r*b=p*c from hc.symm,Int.mul_ediv_cancel_left _ pn]
  exact ⟨s,by simpa using dis⟩

/-- For a fixed lattice line, the square test is also necessary. -/
theorem monic_line_iff {U V : Vector} {n p r : ℤ} (prime : Prime p) (cop : IsCoprime p r)
    (lead : total V=p) (point : total (onLine U V r p)=n*p^3) :
    (∃ k : ℤ, total (onLine U V k 1)=n) ↔
    (∃ s : ℤ, let X := onLine U V r p
      9*(polar V X)^2-12*p*polar X V=p^4*s^2) := by
  obtain ⟨b,c,hb,hc,fac⟩ := factor (L:=1) prime.ne_zero cop (by simpa using lead) point
  have E := polar_discriminant (L:=1) (by simpa using lead) hb hc
  rw [lead] at E
  constructor
  · rintro ⟨k,hk⟩
    have ff := fac k 1
    rw [hk] at ff
    have eq : (p*k-r)*(k^2+b*k+c)=0 := by simpa using ff.symm
    have non : p*k-r≠0 := by
      intro e
      exact (prime.coprime_iff_not_dvd.1 cop) ⟨k,by linear_combination -e⟩
    obtain ⟨s,hs⟩ := (monic_root_iff b c).1 ⟨k,(mul_eq_zero.mp eq).resolve_left non⟩
    exact ⟨s,by simpa [hs] using E⟩
  · rintro ⟨s,hs⟩
    have D := mul_left_cancel₀ (pow_ne_zero _ prime.ne_zero) (hs.symm.trans E)
    obtain ⟨k,hk⟩ := (monic_root_iff b c).2 ⟨s,by simpa using D⟩
    refine ⟨k,?_⟩
    have ff := fac k 1
    exact sub_eq_zero.mp (by simpa [hk] using ff)

/-- A vanishing polar discriminant and a square-free leading cofactor force
the tangent intersection to give an integral representation. -/
theorem polar_tangent_descent {U V : Vector} {n p r L : ℤ} (pn : p≠0) (cop : IsCoprime p r)
    (Ln : L≠0) (free : Squarefree L) (lead : total V=p*L) (point : total (onLine U V r p)=n*p^3)
    (tangent : let X := onLine U V r p
      9*(polar V X)^2-12*total V*polar X V=0) : IsSumOfThreeCubes n := by
  obtain ⟨b,c,hb,hc,fac⟩ := factor pn cop lead point
  have E := polar_discriminant lead hb hc
  have disc := (mul_eq_zero.mp (E.symm.trans tangent)).resolve_left (pow_ne_zero _ pn)
  have hg : 0<Int.gcd (-b) (2*L) := by
    by_contra! bad
    have h := Int.gcd_dvd_right (-b) (2*L)
    rw [show Int.gcd (-b) (2*L)=0 by omega] at h
    simp at h
    contradiction
  obtain ⟨g,a,d,_,cp,ba,ld⟩ := Int.exists_gcd_one' hg
  have tan : 2*L*a+b*d=0 := by linear_combination a*ld-d*ba
  apply repeated_descent fac free (Int.isCoprime_iff_gcd_eq_one.2 cp).symm _ tan
  apply mul_left_cancel₀ (show 4*L≠0 from mul_ne_zero (by decide) Ln)
  linear_combination (2*L*a+b*d)*tan-d^2*disc

/-- A second, distinct point tangent to a lattice line puts its reduced
parameter denominator in the square part of the leading coefficient. -/
theorem center_square_divisor {U V : Vector} {n p r a d L : ℤ} (pn : p≠0) (pr : IsCoprime p r)
    (cop : IsCoprime d a) (distinct : p*a-r*d≠0) (lead : total V=p*L)
    (source : total (onLine U V r p)=n*p^3) (center : total (onLine U V a d)=n*d^3)
    (tangent : polar (onLine U V a d) V=0) : p*d^2∣total V := by
  obtain ⟨b,c,hb,hc,fac⟩ := factor pn pr lead source
  have f := fac a d
  rw [center,sub_self] at f
  have q := (mul_eq_zero.mp f.symm).resolve_left distinct
  have e : polar (onLine U V a d) V=d^2*polar U V+2*d*a*polar V U+a^2*total V := by
    unfold onLine polar total;ring
  rw [tangent,lead] at e
  have t : (p*a-r*d)*(2*L*a+b*d)=0 := by
    linear_combination -3*e+2*a*d*hb+d^2*hc-p*q
  obtain ⟨k,hk⟩ := repeated_denominator cop q ((mul_eq_zero.mp t).resolve_left distinct)
  exact ⟨k,by rw [lead,hk];ring⟩

/-- An input-only version. Pick a direction of cubic sum p with the same
projective residue as the numerator. One integer square test then suffices. -/
theorem cancel_from_residues {n p r s : ℤ} {X V : Vector} (prime : Prime p)
    (i : Fin 3) (primitive : ¬p∣X i) (point : total X=n*p^3) (lead : total V=p)
    (aligned : ∀ j, p∣X j-r*V j)
    (square : 9*(polar V X)^2-12*p*polar X V=p^4*s^2) : IsSumOfThreeCubes n := by
  let U : Vector := fun j => (X j-r*V j)/p
  have rep : onLine U V r p=X := by
    funext j
    have val := Int.ediv_mul_cancel (aligned j)
    dsimp [onLine,U]
    linear_combination val
  have cop : IsCoprime p r := prime.coprime_iff_not_dvd.2 (fun d =>
    primitive (by have h := dvd_add (aligned i) (dvd_mul_of_dvd_left d (V i));simpa using h))
  exact polar_square_descent prime.ne_zero cop lead (rep ▸ point) (rep ▸ square)

end ThreeCubesResearch.SplitLatticeQuadratic
