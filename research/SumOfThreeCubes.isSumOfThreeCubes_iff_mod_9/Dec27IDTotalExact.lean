import Dec27IDTotalBinary

/-! Exact input denominator from one primitive complement. -/
namespace ThreeCubesResearch.ID.TotalDen

open RyleySquareDenominator

theorem exact_input {d : ℕ} {x y z : ℚ} {n u v : ℤ}
    (he : x^3+y^3+z^3=n)
    (hu : (d:ℚ)*(y+z)=u) (hv : (d:ℚ)*(x+z)=v) (hc : IsCoprime (d:ℤ) u) :
    commonDen x y z=d := by
  apply Nat.dvd_antisymm ((complements he d).mpr ⟨u,v,hu,hv⟩)
  let k := commonDen x y z
  obtain ⟨a,_,ha,_⟩ := (complements he k).mp dvd_rfl
  apply Int.natCast_dvd_natCast.mp
  change (d:ℤ) ∣ (k:ℤ)
  apply hc.dvd_of_dvd_mul_left
  refine ⟨a,?_⟩
  have eq : (u:ℚ)*k=(d:ℚ)*a := by linear_combination (d:ℚ)*ha-(k:ℚ)*hu
  exact_mod_cast eq

theorem family {d : ℕ} {n a b c : ℤ} {s t : ℚ} (hd : 0 < d)
    (ha : ((d:ℚ)^3-1)*t-d*s=a)
    (hb : (d:ℚ)*s-(d^3+1:ℚ)*t=b)
    (hc : s+2*t=c)
    (hn : levelForm (d:ℚ) s t=n)
    (hp : IsCoprime (d:ℤ) (b+c)) :
    let x := (d:ℚ)^2*t-(s+t)/d
    let y := (d:ℚ)^2*t+(s+t)/d
    let z := s-2*(d:ℚ)^2*t
    plane d x y z ∧ commonDen x y z=d ∧ x^3+y^3+z^3=n ∧
    first d x y z=a ∧ second d x y z=b ∧ third d x y z=c ∧ a^3+b^3+c^3=n := by
  obtain ⟨hp',_,he,h1,h2,h3⟩ := param d s t (by exact_mod_cast hd.ne')
  have ha' := h1.trans ha
  have hb' := h2.trans hb
  have hc' := h3.trans hc
  have hh := he.trans hn
  obtain ⟨_,hu,hv,_⟩ := linear (d:ℚ) ((d:ℚ)^2*t-(s+t)/d)
      ((d:ℚ)^2*t+(s+t)/d) (s-2*(d:ℚ)^2*t)
  rw [hb',hc'] at hu
  rw [ha',hc'] at hv
  refine ⟨hp',exact_input (u:=b+c) (v:=-(a+c)) hh ?_ ?_ hp,
    hh,ha',hb',hc',?_⟩
  · push_cast
    exact hu.symm
  · push_cast
    linear_combination hv
  · obtain ⟨_,hg,_⟩ := param_image (d:ℚ) s t
    rw [ha,hb,hc,hn] at hg
    exact_mod_cast hg

#print axioms exact_input
#print axioms family
end ThreeCubesResearch.ID.TotalDen
