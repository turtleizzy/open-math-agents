import Dec27IDScale

/-! Three values of the first parameter suffice at primes away from six. -/
namespace ThreeCubesResearch.ID.Sextic.Scale
open GUCone.Approx

theorem axis_bezout (n : ℤ) :
    ∃ a b c : ℤ, a * axis 1 n + b * axis (-2) n + c * axis (-1) n = 2 := by
  refine ⟨47876411003066*n^3 + 312659241343412*n^2 + 100346466998094*n + 7876448361721885,
    11705658087357*n^3 - 181887917972778*n^2 + 1015690947887592*n - 3184839434998593,
    -59582069090423*n^3 + 850168212865400*n^2 - 4131157556366335*n + 12266646840002225, ?_⟩
  simp only [axis]
  ring

variable {a b c m r s t v n : ℤ}

private theorem combine_support (h : IsCoprime m 2) (ha : Supported a m)
    (hb : Supported b m) (he : ∃ x y z : ℤ, x*a + y*b + z*c = 2) :
    IsCoprime m c := by
  obtain ⟨x,y,z,e⟩ := he
  obtain ⟨i,j,f⟩ := h
  have u : IsCoprime a (i*m + j*y*b + j*z*c) :=
    ⟨j*x,1,by linear_combination f + j*e⟩
  obtain ⟨k,l,g⟩ := ha u
  have w : IsCoprime b ((k+l*i)*m + l*j*z*c) :=
    ⟨l*j*y,1,by linear_combination g⟩
  obtain ⟨p,q,r⟩ := hb w
  exact ⟨p+q*(k+l*i),q*l*j*z,by linear_combination r⟩

def Good (m n v : ℤ) : Prop := IsCoprime m v ∧ IsCoprime m (axis v n)

theorem Good.change (h : Good m n v) (ht : t ≡ v [ZMOD m]) : Good m n t := by
  have he : axis t n ≡ axis v n [ZMOD m] := by
    simp only [axis]
    gcongr
  exact ⟨coprime_mod ht h.1, coprime_mod he h.2⟩

theorem Good.combine (h : IsCoprime a b) (ha : Good a n s) (hb : Good b n t) :
    ∃ v, Good (a*b) n v := by
  obtain ⟨u,hu,hv⟩ := crt h s t
  obtain ⟨h1,h2⟩ := ha.change hu
  obtain ⟨h3,h4⟩ := hb.change hv
  exact ⟨u,h1.mul_left h3,h2.mul_left h4⟩

theorem away (n : ℤ) (hm : m ≠ 0) (hc : IsCoprime m 6) :
    ∃ v, Good m n v := by
  have h2 : IsCoprime m 2 := hc.of_isCoprime_of_dvd_right (by decide)
  obtain ⟨a,b,rfl,ha,hb⟩ := part (axis 1 n) hm
  have ha2 := coprime_factor h2 (dvd_mul_right a b)
  obtain ⟨r,s,he,hr,hs⟩ := part (axis (-2) n) (left_ne_zero_of_mul hm)
  have hr1 := coprime_factor ha2 (show r ∣ a from ⟨s,he⟩)
  have hs1 := coprime_factor ha2 (show s ∣ a from ⟨r,by rw [he,mul_comm]⟩)
  have hrr : Supported (axis 1 n) r :=
    fun _ hh => coprime_factor (ha hh) ⟨s,he⟩
  have hgr : Good r n (-1) :=
    ⟨⟨0,-1,by ring⟩, combine_support hr1 hrr hr (axis_bezout n)⟩
  have hgs : Good s n (-2) := ⟨by
    obtain ⟨i,j,e⟩ := hs1
    exact ⟨i,-j,by linear_combination e⟩,hs.symm⟩
  obtain ⟨u,hu⟩ := Good.combine (hr hs) hgr hgs
  rw [← he] at hu
  exact Good.combine (ha hb) hu (show Good b n 1 from ⟨⟨0,1,by ring⟩,hb.symm⟩)

#print axioms axis_bezout
#print axioms away

end ThreeCubesResearch.ID.Sextic.Scale
