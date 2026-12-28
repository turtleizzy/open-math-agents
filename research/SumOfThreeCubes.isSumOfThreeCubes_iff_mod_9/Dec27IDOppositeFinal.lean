import Dec27IDOppositePrime
import Dec27IDOppositeFrame

/-! A uniform bound for the opposite secant at a bounded input denominator.
Only one odd prime divisor to exponent one or two is needed. -/
namespace ThreeCubesResearch.ID.Opposite
open _root_.ThreeCubesResearch.ID.Opposite.Height

variable {n p N H S E C a r x y z : ℤ} {m s d c : ℚ}

theorem Marker.scaled (b : Marker p n) (hh : H≠0) (he : N=n*H^3) (t : ℚ) :
    t^3≠(N:ℚ) := by
  intro h
  apply b.noncube (t/H)
  have hh' : (H:ℚ)≠0 := by exact_mod_cast hh
  rw [div_pow,h,he]
  push_cast
  field_simp

private theorem no_aux (hn : ∀ t : ℚ, t^3≠(N:ℚ)) {D : ℤ} (hr : r≠0) (hd : D≠0) :
    a^3+8*r^3*N≠0 ∧ D^3≠ -216*N^2 := by
  constructor
  · intro h
    have he : (a:ℚ)^3+8*(r:ℚ)^3*N=0 := by exact_mod_cast h
    have hr' : (r:ℚ)≠0 := by exact_mod_cast hr
    apply hn (-a/(2*r))
    field_simp
    linear_combination -he
  intro h
  have he : (D:ℚ)^3= -216*(N:ℚ)^2 := by exact_mod_cast h
  have hd' : (D:ℚ)≠0 := by exact_mod_cast hd
  apply hn (-6*N/D)
  field_simp
  linear_combination -(N:ℚ)*he

private theorem no_singular (b : Data n x y z m s d c) (hp : Marker p n)
    (hh : H≠0) (h : Link (n*H^3) S E C a r)
    (hc : c*H=C) (ht : (a:ℚ)*(m+2)=r*S) : K a r S (3*S^2-E^2)≠0 := by
  intro hk
  obtain ⟨i,hi⟩ := b.third_int
  obtain ⟨h1,h2⟩ := h.singular hk
  have ha : (a:ℚ)≠0 := by exact_mod_cast h.ha.ne'
  have hh' : (H:ℚ)≠0 := by exact_mod_cast hh
  have he : (a:ℚ)^2*S+4*(r:ℚ)^2*(n*H^3)=0 := by exact_mod_cast h1
  have hf : (a:ℚ)^2*(C:ℚ)^3=(n*(H:ℚ)^3)*((a:ℚ)^2+3*a*r*S-2*(r:ℚ)^2*S^2) :=
    by exact_mod_cast h2
  rw [←hc,hi] at hf
  apply hp.singular (r:=r*H/a) (c:=i) b.slope_den
  · field_simp
    linear_combination -(r:ℚ)*he-(a:ℚ)^2*ht
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 3 hh'))
  linear_combination hf+(n:ℚ)*(H:ℚ)^3*(2*a*(m+2)+2*r*S-3*a)*ht

theorem Data.bound (b : Data n x y z m s d c) (hs : s≠0) (hm : m+2≠0) (hp : Marker p n) :
    ∃ S : ℤ, s*d.den=S ∧
      |S| ≤ 32659200*(12*((m+2).den:ℤ)*|n*(d.den:ℤ)^3|)^13 := by
  let H : ℤ := d.den
  let N := n*H^3
  let g : ℤ := (m+2).den
  let T := 12*g*|N|
  obtain ⟨S,E,C,a,r,h,hS,hC,ht,hd⟩ := b.link hs hm
  refine ⟨S,hS,?_⟩
  have hh : H≠0 := by unfold H;exact_mod_cast d.den_ne_zero
  have hg : 0<g := by unfold g;exact_mod_cast (m+2).den_pos
  have hn : N≠0 := mul_ne_zero hp.nonzero (pow_ne_zero 3 hh)
  have hc : c*H=C := by simpa only [H,Int.cast_natCast] using hC
  have hk := no_singular b hp hh h hc ht
  obtain ⟨h1,h2⟩ := no_aux (N:=N) (a:=a) (hp.scaled hh rfl) h.hb h.row.dne
  have hN := abs_pos.mpr hn
  have hT : 0<T := by unfold T;positivity
  have hd' : a∣T := by
    have hv : a∣|12*g*N| := by
      rcases le_total 0 (12*g*N) with he|he
      · rw [abs_of_nonneg he];exact hd
      rw [abs_of_nonpos he];exact dvd_neg.mpr hd
    rw [abs_mul,abs_of_pos (show 0<12*g by positivity)] at hv
    exact hv
  have ha : |a|≤T := by
    rw [abs_of_pos h.ha]
    exact Int.le_of_dvd hT hd'
  have hnt : |N|≤T := by unfold T;nlinarith
  exact h.row.bound h1 h.ha.ne' ha hnt (show 1≤T by omega) hk h2

#print axioms Marker.scaled
#print axioms Data.bound

end ThreeCubesResearch.ID.Opposite
