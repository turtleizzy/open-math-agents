import Dec27TwoNormInverse

/-! A criterion over the integers. There are two divisibility tests and one
identity between cubic forms. One of the auxiliary denominators has a bound
that depends only on the target. -/

namespace ThreeCubesResearch.TwoNorm
open NormGrid SumOfThreeCubes

def delta (n p q r w : ℤ) := n*r^2+(q+2*p)*w

def form (n e a p q r w : ℤ) :=
  (e-a)^2*(e*q^3-a*p^3) =
    (e*q+2*a*p)^3-e^2*n*a*w^3+e*n^2*a^2*r^3+3*e*n*a*(e*q+2*a*p)*w*r

structure Data (n e a p q r w : ℤ) : Prop where
  hn : n ≠ 0
  he : e ≠ 0
  ha : a ≠ 0
  hk : e-a ≠ 0
  hp : p ≠ 0
  hw : w ≠ 0
  hD : delta n p q r w ≠ 0
  hu : e*delta n p q r w ∣ 3*(e-a)*p^2
  hb : 3*p*delta n p q r w ∣ (q+2*p)^3-n^2*r^3
  hN : form n e a p q r w

variable {n e a p q r w : ℤ}

theorem cast_delta : (delta n p q r w:ℚ) = den n p q r w := by
  unfold delta den
  push_cast
  rfl

theorem form_iff (he : e ≠ 0) :
    form n e a p q r w ↔ equalNorm n ((a:ℚ)/e) p q r w := by
  have he' : (e:ℚ) ≠ 0 := by exact_mod_cast he
  unfold form equalNorm
  rw [first_norm]
  unfold N second
  rw [← Int.cast_inj (α:=ℚ)]
  push_cast
  field_simp
  ring_nf

theorem data_iff (he : e ≠ 0) :
    Data n e a p q r w ↔
    a ≠ 0 ∧ ∃ U B : ℤ, Integral n ((a:ℚ)/e) p q r w U B ∧
      equalNorm n ((a:ℚ)/e) p q r w := by
  have he' : (e:ℚ) ≠ 0 := by exact_mod_cast he
  have hk : e-a ≠ 0 ↔ 1-(a:ℚ)/e ≠ 0 := by
    simp only [sub_ne_zero,Ne,eq_div_iff he',one_mul,Int.cast_inj]
  have hu (U : ℤ) : 3*(e-a)*p^2=e*delta n p q r w*U ↔
      den n p q r w*(U:ℚ)=3*(1-(a:ℚ)/e)*p^2 := by
    rw [← Int.cast_inj (α:=ℚ)]
    push_cast
    rw [cast_delta]
    field_simp
    constructor <;> intro h <;> linear_combination -h
  have hb (B : ℤ) : (q+2*p)^3-n^2*r^3=3*p*delta n p q r w*B ↔
      3*(p:ℚ)*den n p q r w*B=(q+2*(p:ℚ))^3-(n:ℚ)^2*r^3 := by
    rw [←cast_delta,eq_comm]
    norm_cast
  have hD : delta n p q r w ≠ 0 ↔ den n p q r w ≠ 0 := by
    rw [←cast_delta]
    norm_cast
  constructor
  · intro h
    obtain ⟨U,hU⟩ := h.hu
    obtain ⟨B,hB⟩ := h.hb
    exact ⟨h.ha,U,B,⟨h.hn,hk.mp h.hk,Int.cast_ne_zero.mpr h.hp,Int.cast_ne_zero.mpr h.hw,
      hD.mp h.hD,(hu U).mp hU,(hb B).mp hB⟩,(form_iff he).mp h.hN⟩
  · rintro ⟨ha,U,B,h,hnorm⟩
    exact ⟨h.hn,he,ha,hk.mpr h.hd,Int.cast_ne_zero.mp h.hp,Int.cast_ne_zero.mp h.hw,
      hD.mpr h.hD,⟨U,(hu U).mpr h.hu⟩,⟨B,(hb B).mpr h.hb⟩,(form_iff he).mpr hnorm⟩

theorem Data.solution (h : Data n e a p q r w) : IsSumOfThreeCubes n := by
  obtain ⟨ha,U,B,hI,hN⟩ := (data_iff h.he).mp h
  exact integral_norms hI (div_ne_zero (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr h.he)) hN

#print axioms Data.solution

end ThreeCubesResearch.TwoNorm
