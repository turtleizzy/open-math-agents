import SplitPrimeMassBounds
import SplitPrimeCubicCosets
import SplitPrimeFourier

namespace ThreeCubesResearch.SplitPrimeSpectral

/-- Three real orbit values with these moments share a normalized cubic
equation. Its constant term is constrained by the real discriminant. -/
theorem real_spectrum {p a b c : ℝ} (hp : 0<p) (hs : a+b+c=0)
    (hsq : a^2+b^2+c^2=6*p) :
    ∃ d : ℝ, d^2≤4*p ∧ ∀ z : ℝ, z=a ∨ z=b ∨ z=c → z^3=3*p*z+p*d := by
  have he : a*b+b*c+c*a = -3*p := by
    nlinarith [show (a+b+c)^2=0 by rw [hs]; ring]
  have hb := SplitPrimeMassBounds.discriminant_bound a b c p hs he
  refine ⟨a*b*c/p,?_,?_⟩
  · rw [div_pow,div_le_iff₀ (pow_pos hp 2)]
    nlinarith
  · intro z hz
    have root : (z-a)*(z-b)*(z-c)=0 := by rcases hz with rfl|rfl|rfl <;> ring
    have pd : p*(a*b*c/p)=a*b*c := by field_simp
    rw [pd]
    linear_combination root+z^2*hs-z*he

/-- The moments include the zero frequency. The three nonzero frequency
orbits each have size m; their imaginary parts vanish. -/
theorem spectral_of_moments {p m : ℕ} {a b c : ℂ} (hp : 0<p) (hm : 0<m)
    (card : p=3*m+1) (ha : a.im=0) (hb : b.im=0) (hc : c.im=0)
    (first : (p:ℂ)+m*(a+b+c)=p)
    (second : (p:ℂ)^2+m*(a^2+b^2+c^2)=p*(3*(p:ℂ)-2)) :
    ∃ d : ℝ, d^2≤4*(p:ℝ) ∧ ∀ z : ℂ, z=a ∨ z=b ∨ z=c →
      z^3=3*(p:ℂ)*z+(p:ℂ)*d := by
  have ea : (a.re:ℂ)=a := Complex.ext rfl (by simpa using ha.symm)
  have eb : (b.re:ℂ)=b := Complex.ext rfl (by simpa using hb.symm)
  have ec : (c.re:ℂ)=c := Complex.ext rfl (by simpa using hc.symm)
  rw [← ea,← eb,← ec] at first second
  have f : (p:ℝ)+m*(a.re+b.re+c.re)=p := by exact_mod_cast first
  have s : (p:ℝ)^2+m*(a.re^2+b.re^2+c.re^2)=p*(3*(p:ℝ)-2) := by exact_mod_cast second
  have cr : (p:ℝ)=3*m+1 := by exact_mod_cast card
  have m0 : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have h1 : a.re+b.re+c.re=0 := by
    apply (mul_eq_zero.mp (show (m:ℝ)*(a.re+b.re+c.re)=0 by linarith)).resolve_left m0
  have h2 : a.re^2+b.re^2+c.re^2=6*(p:ℝ) := by
    apply mul_left_cancel₀ m0
    linear_combination s+2*(p:ℝ)*cr
  obtain ⟨d,hd,root⟩ := real_spectrum (p:=(p:ℝ)) (by exact_mod_cast hp) h1 h2
  refine ⟨d,hd,?_⟩
  intro z hz
  rcases hz with h|h|h
  · rw [h,←ea]
    exact_mod_cast root a.re (Or.inl rfl)
  · rw [h,←eb]
    exact_mod_cast root b.re (Or.inr (Or.inl rfl))
  · rw [h,←ec]
    exact_mod_cast root c.re (Or.inr (Or.inr rfl))

private theorem sum_split {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) :
    (∑ t, f t)=f 0+∑ u : (ZMod p)ˣ, f u := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0]
  congr 1
  exact (unitsEquivNeZero.sum_comp (fun t : {t : ZMod p // t≠0} => f t)).symm

/-- Applies the orbit classification for the multiplicative group of the
prime field to a cube-invariant real-valued function. -/
theorem spectral_on_field {p : ℕ} [Fact p.Prime] (hs : p%3=1) (f : ZMod p → ℂ)
    (real : ∀ t, (f t).im=0) (zero : f 0=p)
    (invar : ∀ (t : ZMod p) (u : (ZMod p)ˣ), f (t*(u:ZMod p)^3)=f t)
    (first : ∑ t, f t=(p:ℂ)) (second : ∑ t, (f t)^2=(p:ℂ)*(3*(p:ℂ)-2)) :
    ∃ d : ℝ, d^2≤4*(p:ℝ) ∧ ∀ t : ZMod p, t≠0 → (f t)^3=3*(p:ℂ)*f t+(p:ℂ)*d := by
  obtain ⟨g,orbits,count⟩ := SplitPrimeCubicCosets.three_cosets hs
  let m := (p-1)/3
  let F (u : (ZMod p)ˣ) := f u
  have invF (x v : (ZMod p)ˣ) : F (x*v^3)=F x := by simpa [F] using invar (x:ZMod p) v
  have one := count F invF
  have two := count (fun x => (F x)^2) (fun x v => congrArg (·^2) (invF x v))
  have f1 : (p:ℂ)+m*(F 1+F g+F (g^2))=p := by
    rw [sum_split,zero] at first
    exact (congrArg ((p:ℂ)+·) one).symm.trans first
  have f2 : (p:ℂ)^2+m*((F 1)^2+(F g)^2+(F (g^2))^2)=p*(3*(p:ℂ)-2) := by
    rw [sum_split (fun t => (f t)^2),zero] at second
    exact (congrArg ((p:ℂ)^2+·) two).symm.trans second
  have pp := Fact.out (p:=p.Prime)
  have hp := pp.one_lt
  have hm : 0<m := by dsimp [m]; omega
  have card : p=3*m+1 := by dsimp [m]; omega
  obtain ⟨d,hd,root⟩ := spectral_of_moments pp.pos hm card (real _) (real _) (real _) f1 f2
  refine ⟨d,hd,?_⟩
  intro t ht
  let u := Units.mk0 t ht
  obtain ⟨i,v,eqn⟩ := orbits u
  have covered : F u=F (g^i.val) := by rw [eqn,invF]
  apply root
  change F u=F 1 ∨ F u=F g ∨ F u=F (g^2)
  rw [covered]
  fin_cases i <;> simp

/-- The actual three-cube exponential sums obey a common cubic equation. -/
theorem spectrum {p : ℕ} [Fact p.Prime] (hs : p%3=1)
    (pairs : SplitPrimeFourier.pairZero p=1+3*(p-1)) :
    ∃ d : ℝ, d^2≤4*(p:ℝ) ∧ ∀ t : ZMod p, t≠0 →
      (SplitPrimeFourier.S p t)^3=3*(p:ℂ)*SplitPrimeFourier.S p t+(p:ℂ)*d := by
  apply spectral_on_field hs (SplitPrimeFourier.S p) (SplitPrimeFourier.S_real p)
    (SplitPrimeFourier.S_zero p) SplitPrimeFourier.S_cube_unit SplitPrimeFourier.first
  have h1 : 1≤p := (Fact.out (p:=p.Prime)).one_lt.le
  rw [SplitPrimeFourier.second,pairs]
  push_cast [Nat.cast_sub h1]
  ring

#print axioms spectrum

#print axioms spectral_on_field
#print axioms real_spectrum
#print axioms spectral_of_moments
end ThreeCubesResearch.SplitPrimeSpectral
